/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Data.Matrix.Mul
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Ozaki Scheme II Multi-Precision Emulation (FP4 / FP6 / FP8 -> FP64) & BLIS K-Panel Exactness

This module extends `OzakiIICRTExactness` and `OzakiISliceExactness` with kernel-checked
foundations for sub-8-bit Ozaki Scheme II emulation (`arXiv:2609.37693`, base-13 FP4 limb
representation, FP6/FP8 complete residue tables, combinatorial GEMM-count optimality bounds,
exact dyadic block-scaling for FP64 dot products, and noncommutative BLIS/FAMLIES K-panel matrix
multiplication recovery):

1. **Sub-Byte Exact Integer Grids & Complete Residue Systems**:
   * `fp4E2M1Doubled` (`2 * FP4 E2M1`, 15 elements, `fp4Base13Digits ⊆ [-8, 8]`),
     `fp6E2M3Scaled8` (`8 * FP6 E2M3`, 63 elements, `|d| ≤ 60`, containing `[-16, 16]`), and
     `fp8E4M3Integers` (109 exact integers in `FP8 E4M3`, `|d| ≤ 448`, containing `[-16, 16]`).
   * `fp4E2M1Doubled_not_complete_gt_13`: exact obstruction proving `m = 13` is the strict
     maximum modulus covered by `2 * FP4 E2M1` in a single GEMM (explicit counterexamples
     at `m = 14, 15` and Finset pigeonhole for `m ≥ 16`).
2. **Constructive Base-13 FP4 Limb Representation, 2-Limb / Karatsuba Identities & FP32 Accumulators**:
   * Recursive encoder `fp4Base13Encode` into signed `fp4Base13Digits` with exact base-13 decoding
     (`evalRadix_fp4Base13Encode`), `L`-limb dot-product identity, 2-term residue completeness for
     symmetric contiguous digits (`two_limb_complete_of_contiguous`), `B²`-modulus completeness
     (`two_limb_complete_mod_sq`), 4-GEMM modular congruence, and 3-GEMM Karatsuba identity.
   * Error-free FP32 (`≤ 2^24`) accumulator proofs for FP4 base-13 (`K ≤ 2^18`), FP6 E2M3 (`K ≤ 4660`),
     and FP8 E4M3 (`K ≤ 64`).
3. **Verified Hybrid CRT Modulus Tables Clearing `2^114`**:
   * `fp4HybridModuli20` (`65` FP4 GEMMs: 5 one-GEMM + 15 explicitly verified 2-term base-13
     moduli),
   * `fp6E2M3HybridModuli20` (`35` FP6 GEMMs: 15 one-GEMM + 5 two-limb base-33 moduli `≤ 1089`),
   * `fp8E4M3HybridModuli21` (`30` FP8 GEMMs: 18 one-GEMM + 3 two-limb base-33 moduli `≤ 1089`),
     all pairwise coprime with product `> 2^114` and full Garner CRT recovery from arbitrary
     modular dot-product representatives.
4. **Combinatorial GEMM-Count Lower Bounds (`arXiv:2609.37693`)**:
   * `int8_min_gemm_count_for_fp64` (`15 ≤ GEMMs` for INT8, certifying `gb10Moduli15` optimal),
   * `fp4_base13_min_gemm_count_general` (`31 ≤ GEMMs` at base efficiency `13`), and
   * `fp4_hybrid_1_and_4gemm_exact_optimality` proving `61 ≤ 5 + 4 * k` lower bound in the
     1-GEMM + 4-GEMM (`m ≤ 169`) family.
5. **Exact Dyadic Block-Scaling Bridge & Noncommutative BLIS K-Panel Matrix Recovery**:
   * `dyadic_ozaki_ii_exact_real_dot_product` (bridging arbitrary dyadic mantissa-exponent blocks to
     exact CRT integer dot products),
   * `ozaki_ii_matrix_gemm_exact_recovery` & `blis_k_panel_matrix_mul_eq` over noncommutative
     matrices, plus explicit T16 witness `ozaki_ii_noncomm_matrix_gemm_witness`.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation

open scoped BigOperators
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiISliceExactness

/-! ## 1. Sub-Byte Exact Integer Grids & Complete Residue Systems -/

section ResidueAlphabets

/-- A finite integer alphabet `alphabet` forms a complete residue system modulo `m`
when every residue `r : Fin m` is represented by some `d ∈ alphabet`. -/
def CompleteResidueSystem (alphabet : List ℤ) (m : ℕ) : Prop :=
  ∀ r : Fin m, ∃ d ∈ alphabet, d ≡ (r : ℤ) [ZMOD (m : ℤ)]

/-- A finite integer alphabet `alphabet` forms a 2-term residue system modulo `m`
with multiplier `c : ℤ` when every `r : Fin m` satisfies `d₀ + c * d₁ ≡ r [ZMOD m]`
for some `d₀, d₁ ∈ alphabet`. -/
def TwoTermCompleteResidueSystem (alphabet : List ℤ) (m : ℕ) (c : ℤ) : Prop :=
  ∀ r : Fin m, ∃ d₀ ∈ alphabet, ∃ d₁ ∈ alphabet,
    d₀ + c * d₁ ≡ (r : ℤ) [ZMOD (m : ℤ)]

/-- Boolean decision procedure checking whether every residue `0..m-1` occurs in `alphabet`. -/
def hasCompleteResidue (alphabet : List ℤ) (m : ℕ) : Bool :=
  (List.range m).all fun r => alphabet.any fun d => decide (d % (m : ℤ) = (r : ℤ) % (m : ℤ))

theorem completeResidueSystem_of_hasCompleteResidue {alphabet : List ℤ} {m : ℕ}
    (h : hasCompleteResidue alphabet m = true) :
    CompleteResidueSystem alphabet m := by
  intro r
  unfold hasCompleteResidue at h
  simp only [List.all_eq_true, List.mem_range, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd_mem, hd_mod⟩ := h r.val r.isLt
  exact ⟨d, hd_mem, hd_mod⟩

/-- O(m) witness checker verifying that the `k`-th pair `(d₀, d₁)` in `ws` belongs to
`alphabet` and satisfies `d₀ + c * d₁ ≡ r + k [ZMOD m]`. -/
def checkTwoTermWitnessAux (alphabet : List ℤ) (m : ℕ) (c : ℤ) (r : ℕ) : List (ℤ × ℤ) → Bool
  | [] => true
  | p :: ws =>
      alphabet.elem p.1 && alphabet.elem p.2 &&
        decide ((p.1 + c * p.2) % (m : ℤ) = (r : ℤ) % (m : ℤ)) &&
        checkTwoTermWitnessAux alphabet m c (r + 1) ws

theorem twoTermComplete_of_witnessAux {alphabet : List ℤ} {m : ℕ} {c : ℤ} :
    ∀ (ws : List (ℤ × ℤ)) (r : ℕ),
      checkTwoTermWitnessAux alphabet m c r ws = true →
      ∀ k, r ≤ k → k < r + ws.length →
        ∃ d₀ ∈ alphabet, ∃ d₁ ∈ alphabet, d₀ + c * d₁ ≡ (k : ℤ) [ZMOD (m : ℤ)]
  | [], r, _, k, hr, hk => by simp at hk; omega
  | p :: ws, r, h, k, hr, hk => by
      unfold checkTwoTermWitnessAux at h
      simp only [Bool.and_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h
      rcases h with ⟨⟨⟨hp1, hp2⟩, hmod⟩, hrest⟩
      rcases Nat.eq_or_lt_of_le hr with rfl | hgt
      · exact ⟨p.1, hp1, p.2, hp2, hmod⟩
      · exact twoTermComplete_of_witnessAux ws (r + 1) hrest k hgt
          (by simp only [List.length] at hk; omega)

/-- Divide-and-conquer wrapper splitting the residue check into chunks of length `≤ 64`
to keep kernel recursion depth bounded well below `maxRecDepth`. -/
def checkSplit64 (alphabet : List ℤ) (m : ℕ) (c : ℤ) (ws : List (ℤ × ℤ)) : Bool :=
  let w1 := ws.take 64
  let w2 := (ws.drop 64).take 64
  let w3 := ws.drop 128
  decide (w1.length + w2.length + w3.length = m) &&
    checkTwoTermWitnessAux alphabet m c 0 w1 &&
    checkTwoTermWitnessAux alphabet m c w1.length w2 &&
    checkTwoTermWitnessAux alphabet m c (w1.length + w2.length) w3

theorem twoTermComplete_of_split64 {alphabet : List ℤ} {m : ℕ} {c : ℤ}
    (ws : List (ℤ × ℤ)) (h : checkSplit64 alphabet m c ws = true) :
    TwoTermCompleteResidueSystem alphabet m c := by
  intro r
  unfold checkSplit64 at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hlen, h1⟩, h2⟩, h3⟩
  set w1 := ws.take 64
  set w2 := (ws.drop 64).take 64
  set w3 := ws.drop 128
  by_cases hA : r.val < w1.length
  · exact twoTermComplete_of_witnessAux w1 0 h1 r.val (Nat.zero_le _) (by omega)
  · by_cases hB : r.val < w1.length + w2.length
    · exact twoTermComplete_of_witnessAux w2 w1.length h2 r.val (by omega) hB
    · exact twoTermComplete_of_witnessAux w3 (w1.length + w2.length) h3 r.val (by omega)
        (by have hr := r.isLt; omega)

/-- Doubled FP4 E2M1 grid `2 * {0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}` (15 integers). -/
def fp4E2M1Doubled : List ℤ :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8, 12, -12]

/-- Signed 13-element digit subset of `fp4E2M1Doubled` forming a complete residue system
modulo `13` with `|d| ≤ 8`. -/
def fp4Base13Digits : List ℤ :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 6, -6, 8, -8]

theorem fp4Base13Digits_subset_fp4E2M1Doubled :
    ∀ d ∈ fp4Base13Digits, d ∈ fp4E2M1Doubled := by
  intro d hd
  simp only [fp4Base13Digits, fp4E2M1Doubled, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

theorem fp4Base13Digits_abs_le_eight :
    ∀ d ∈ fp4Base13Digits, |d| ≤ 8 := by
  intro d hd
  simp only [fp4Base13Digits, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem fp4Base13Digits_complete_mod_13 : CompleteResidueSystem fp4Base13Digits 13 :=
  completeResidueSystem_of_hasCompleteResidue (by decide)

/-- Scaled FP6 E2M3 exact grid `8 * FP6_E2M3` (63 integers, `|d| ≤ 60`). -/
def fp6E2M3Scaled8 : List ℤ :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8,
   9, -9, 10, -10, 11, -11, 12, -12, 13, -13, 14, -14, 15, -15,
   16, -16, 18, -18, 20, -20, 22, -22, 24, -24, 26, -26, 28, -28, 30, -30,
   32, -32, 36, -36, 40, -40, 44, -44, 48, -48, 52, -52, 56, -56, 60, -60]

theorem fp6E2M3Scaled8_abs_le_60 :
    ∀ d ∈ fp6E2M3Scaled8, |d| ≤ 60 := by
  intro d hd
  have hcheck : (fp6E2M3Scaled8.all fun x => decide (|x| ≤ 60)) = true := by decide
  rw [List.all_eq_true] at hcheck
  exact decide_eq_true_eq.mp (hcheck d hd)

theorem fp6E2M3Scaled8_contains_sym16 :
    ∀ d : ℤ, |d| ≤ 16 → d ∈ fp6E2M3Scaled8 := by
  intro d hd
  have hlo : -16 ≤ d := (abs_le.mp hd).1
  have hhi : d ≤ 16 := (abs_le.mp hd).2
  interval_cases d <;> simp [fp6E2M3Scaled8]

/-- Exact integer subset representable in FP8 E4M3 (`|d| ≤ 448`, 109 integers). -/
def fp8E4M3Integers : List ℤ :=
  [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5, 6, -6, 7, -7, 8, -8,
   9, -9, 10, -10, 11, -11, 12, -12, 13, -13, 14, -14, 15, -15, 16, -16,
   18, -18, 20, -20, 22, -22, 24, -24, 26, -26, 28, -28, 30, -30, 32, -32,
   36, -36, 40, -40, 44, -44, 48, -48, 52, -52, 56, -56, 60, -60, 64, -64,
   72, -72, 80, -80, 88, -88, 96, -96, 104, -104, 112, -112, 120, -120, 128, -128,
   144, -144, 160, -160, 176, -176, 192, -192, 208, -208, 224, -224, 240, -240, 256, -256,
   288, -288, 320, -320, 352, -352, 384, -384, 416, -416, 448, -448]

theorem fp8E4M3Integers_abs_le_448 :
    ∀ d ∈ fp8E4M3Integers, |d| ≤ 448 := by
  intro d hd
  have hcheck : (fp8E4M3Integers.all fun x => decide (|x| ≤ 448)) = true := by decide
  rw [List.all_eq_true] at hcheck
  exact decide_eq_true_eq.mp (hcheck d hd)

theorem fp8E4M3Integers_contains_sym16 :
    ∀ d : ℤ, |d| ≤ 16 → d ∈ fp8E4M3Integers := by
  intro d hd
  have hlo : -16 ≤ d := (abs_le.mp hd).1
  have hhi : d ≤ 16 := (abs_le.mp hd).2
  interval_cases d <;> simp [fp8E4M3Integers]

private theorem fp4E2M1Doubled_not_complete_14 : ¬ CompleteResidueSystem fp4E2M1Doubled 14 := by
  intro h
  rcases h ⟨5, by decide⟩ with ⟨d, hd, hmod⟩
  simp only [fp4E2M1Doubled, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [Int.ModEq] at hmod

private theorem fp4E2M1Doubled_not_complete_15 : ¬ CompleteResidueSystem fp4E2M1Doubled 15 := by
  intro h
  rcases h ⟨5, by decide⟩ with ⟨d, hd, hmod⟩
  simp only [fp4E2M1Doubled, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl <;> simp [Int.ModEq] at hmod

/-- **FP4 Single-GEMM Modulus Ceiling Theorem**: `m = 13` is the strict maximum modulus
covered as a complete residue system by the 15-element doubled FP4 E2M1 grid
(`fp4E2M1Doubled`): `m = 14, 15` miss residue `5`, and every `m ≥ 16` fails by pigeonhole. -/
theorem fp4E2M1Doubled_not_complete_gt_13 (m : ℕ) (hm : 13 < m) :
    ¬ CompleteResidueSystem fp4E2M1Doubled m := by
  have hm14_ge : 14 ≤ m := hm
  rcases Nat.lt_trichotomy m 15 with hm14 | rfl | hm16
  · have hm_eq : m = 14 := by omega
    subst hm_eq
    exact fp4E2M1Doubled_not_complete_14
  · exact fp4E2M1Doubled_not_complete_15
  · intro h
    let S : Finset ℤ := fp4E2M1Doubled.toFinset.image fun d : ℤ => d % (m : ℤ)
    let T : Finset ℤ := (Finset.range m).image fun r : ℕ => (r : ℤ)
    have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast (lt_trans (by decide : 0 < 13) hm)
    have hsub : T ⊆ S := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
      have hr_lt : r < m := Finset.mem_range.mp hr
      rcases h ⟨r, hr_lt⟩ with ⟨d, hd, hmod⟩
      refine Finset.mem_image.mpr ⟨d, List.mem_toFinset.mpr hd, ?_⟩
      change d % (m : ℤ) = (r : ℤ) % (m : ℤ) at hmod
      rw [hmod, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr_lt)]
    have hT_card : T.card = m := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hS_card : S.card ≤ 15 := by
      calc
        S.card ≤ fp4E2M1Doubled.toFinset.card := Finset.card_image_le
        _ ≤ fp4E2M1Doubled.length := List.toFinset_card_le _
        _ = 15 := by decide
    have hle := Finset.card_le_card hsub
    omega

/-- The 5 pairwise-coprime 1-GEMM moduli achievable by doubled FP4 E2M1 (`prod = 72072`). -/
def fp4SingleGemmModuli : List ℕ := [13, 11, 9, 8, 7]

theorem fp4SingleGemmModuli_pos : ∀ m ∈ fp4SingleGemmModuli, 0 < m := by decide

theorem fp4SingleGemmModuli_pairwise_coprime : fp4SingleGemmModuli.Pairwise Nat.Coprime := by
  decide

theorem fp4SingleGemmModuli_prod : fp4SingleGemmModuli.prod = 72072 := by norm_num [fp4SingleGemmModuli]

theorem fp4SingleGemmModuli_complete :
    ∀ m ∈ fp4SingleGemmModuli, CompleteResidueSystem fp4E2M1Doubled m := by
  intro m hm
  apply completeResidueSystem_of_hasCompleteResidue
  have hcheck : (fp4SingleGemmModuli.all fun k => hasCompleteResidue fp4E2M1Doubled k) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  exact hcheck m hm

/-- The 15 pairwise-coprime 1-GEMM moduli achievable by scaled FP6 E2M3 (`|d| ≤ 60`). -/
def fp6E2M3SingleGemmModuli : List ℕ :=
  [49, 47, 43, 41, 37, 32, 31, 29, 27, 25, 23, 19, 17, 13, 11]

theorem fp6E2M3SingleGemmModuli_complete :
    ∀ m ∈ fp6E2M3SingleGemmModuli, CompleteResidueSystem fp6E2M3Scaled8 m := by
  intro m hm
  apply completeResidueSystem_of_hasCompleteResidue
  have hcheck : (fp6E2M3SingleGemmModuli.all fun k => hasCompleteResidue fp6E2M3Scaled8 k) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  exact hcheck m hm

/-- The 18 pairwise-coprime 1-GEMM moduli achievable by exact FP8 E4M3 integers (`|d| ≤ 448`). -/
def fp8E4M3SingleGemmModuli : List ℕ :=
  [71, 65, 61, 59, 53, 49, 47, 43, 41, 37, 32, 31, 29, 27, 23, 19, 17, 11]

theorem fp8E4M3SingleGemmModuli_complete :
    ∀ m ∈ fp8E4M3SingleGemmModuli, CompleteResidueSystem fp8E4M3Integers m := by
  intro m hm
  apply completeResidueSystem_of_hasCompleteResidue
  have hcheck : (fp8E4M3SingleGemmModuli.all fun k => hasCompleteResidue fp8E4M3Integers k) = true := by
    decide
  rw [List.all_eq_true] at hcheck
  exact hcheck m hm

end ResidueAlphabets

/-! ## 2. Base-13 FP4 Limb Representation, 2-Limb / Karatsuba Identities & FP32 Accumulators -/

section Base13AndMultiLimb

/-- Constructive signed digit representative of `x : ℤ` modulo `13` lying inside
`fp4Base13Digits = {-8,-6,-4,-3,-2,-1,0,1,2,3,4,6,8}`. -/
def fp4Base13Digit (x : ℤ) : ℤ :=
  let r := x % 13
  if r ≤ 4 then r
  else if r = 5 then -8
  else if r = 6 then 6
  else if r = 7 then -6
  else if r = 8 then 8
  else if r = 9 then -4
  else if r = 10 then -3
  else if r = 11 then -2
  else -1

theorem fp4Base13Digit_mem (x : ℤ) : fp4Base13Digit x ∈ fp4Base13Digits := by
  dsimp only [fp4Base13Digit, fp4Base13Digits]
  have hr0 : 0 ≤ x % 13 := Int.emod_nonneg x (by norm_num)
  have hr13 : x % 13 < 13 := Int.emod_lt_of_pos x (by norm_num)
  split_ifs with h1
  · have hcases : x % 13 = 0 ∨ x % 13 = 1 ∨ x % 13 = 2 ∨ x % 13 = 3 ∨ x % 13 = 4 := by omega
    rcases hcases with h | h | h | h | h <;> simp [h]
  all_goals simp

theorem fp4Base13Digit_abs_le (x : ℤ) : |fp4Base13Digit x| ≤ 8 :=
  fp4Base13Digits_abs_le_eight _ (fp4Base13Digit_mem x)

theorem fp4Base13Digit_modEq (x : ℤ) : fp4Base13Digit x ≡ x [ZMOD 13] := by
  dsimp only [fp4Base13Digit]
  have hr0 : 0 ≤ x % 13 := Int.emod_nonneg x (by norm_num)
  have hr13 : x % 13 < 13 := Int.emod_lt_of_pos x (by norm_num)
  have hmod : x % 13 ≡ x [ZMOD 13] := Int.mod_modEq x 13
  rw [Int.modEq_iff_dvd] at hmod ⊢
  rcases hmod with ⟨k, hk⟩
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 <;>
    [refine ⟨k, ?_⟩; refine ⟨k + 1, ?_⟩; refine ⟨k, ?_⟩; refine ⟨k + 1, ?_⟩;
     refine ⟨k, ?_⟩; refine ⟨k + 1, ?_⟩; refine ⟨k + 1, ?_⟩; refine ⟨k + 1, ?_⟩;
     refine ⟨k + 1, ?_⟩] <;> omega

theorem fp4Base13_div_exact (x : ℤ) :
    x = fp4Base13Digit x + 13 * ((x - fp4Base13Digit x) / 13) := by
  have hdvd : (13 : ℤ) ∣ x - fp4Base13Digit x := Int.modEq_iff_dvd.mp (fp4Base13Digit_modEq x)
  have hmul : 13 * ((x - fp4Base13Digit x) / 13) = x - fp4Base13Digit x :=
    Int.mul_ediv_cancel' hdvd
  linarith

theorem fp4Base13_quot_natAbs_lt {x : ℤ} (hx : x ≠ 0) :
    ((x - fp4Base13Digit x) / 13).natAbs < x.natAbs := by
  have hdiv := fp4Base13_div_exact x
  rcases abs_le.mp (fp4Base13Digit_abs_le x) with ⟨hd_lo, hd_hi⟩
  set q : ℤ := (x - fp4Base13Digit x) / 13
  have hq : x = fp4Base13Digit x + 13 * q := hdiv
  zify
  rcases abs_cases q with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases abs_cases x with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

/-- Evaluate a little-endian radix-`B` limb list `d₀ :: d₁ :: ...`. -/
def evalRadix (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + B * evalRadix B ds

/-- Recursive base-13 encoder expressing any integer `x` as a little-endian list
of signed `fp4Base13Digits` elements (`|d| ≤ 8`). -/
def fp4Base13Encode (x : ℤ) : List ℤ :=
  if hx : x = 0 then []
  else
    let d := fp4Base13Digit x
    let q := (x - d) / 13
    d :: fp4Base13Encode q
termination_by x.natAbs
decreasing_by
  exact fp4Base13_quot_natAbs_lt hx

theorem evalRadix_fp4Base13Encode (x : ℤ) :
    evalRadix 13 (fp4Base13Encode x) = x := by
  conv_lhs => unfold fp4Base13Encode
  split_ifs with hx
  · subst hx; rfl
  · dsimp only [evalRadix]
    rw [evalRadix_fp4Base13Encode ((x - fp4Base13Digit x) / 13)]
    exact (fp4Base13_div_exact x).symm
termination_by x.natAbs
decreasing_by
  exact fp4Base13_quot_natAbs_lt hx

theorem fp4Base13Encode_mem_digits (x : ℤ) :
    ∀ d ∈ fp4Base13Encode x, d ∈ fp4Base13Digits := by
  intro d hd
  conv at hd => lhs; unfold fp4Base13Encode
  split_ifs at hd with hx
  · simp at hd
  · simp only [List.mem_cons] at hd
    rcases hd with rfl | htail
    · exact fp4Base13Digit_mem x
    · exact fp4Base13Encode_mem_digits ((x - fp4Base13Digit x) / 13) d htail
termination_by x.natAbs
decreasing_by
  exact fp4Base13_quot_natAbs_lt hx

/-- General `L`-limb bilinear radix dot-product expansion: exact equality between the
dot product of `L`-limb radix-`B` integers and weighted sums of limb-pair dot products. -/
def limbDotSum {K L : ℕ} (B : ℤ) (a b : Fin K → Fin L → ℤ) : ℤ :=
  ∑ r : Fin L, ∑ s : Fin L, B ^ (r.val + s.val) * (∑ i : Fin K, a i r * b i s)

theorem radix_limb_dot_product_exact {K L : ℕ} (B : ℤ)
    (a b : Fin K → Fin L → ℤ) :
    (∑ i : Fin K, (∑ r : Fin L, a i r * B ^ r.val) * (∑ s : Fin L, b i s * B ^ s.val)) =
      limbDotSum B a b := by
  unfold limbDotSum
  have hexp (i : Fin K) :
      (∑ r : Fin L, a i r * B ^ r.val) * (∑ s : Fin L, b i s * B ^ s.val) =
        ∑ r : Fin L, ∑ s : Fin L, B ^ (r.val + s.val) * (a i r * b i s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [pow_add]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]

/-- **2-Limb Complete Residue Coverage for Symmetric Contiguous Alphabets**:
if `D` contains every integer in `[-H, H]` and `1 ≤ m ≤ (2 * H + 1) ^ 2`, then every
`x : ℤ` admits `d₀, d₁ ∈ D` with `d₀ + (2 * H + 1) * d₁ ≡ x [ZMOD m]` (and exact representation
for every symmetric residue in `[-m/2, m/2]`). -/
theorem two_limb_complete_of_contiguous (D : List ℤ) (H : ℕ)
    (hD : ∀ d : ℤ, |d| ≤ (H : ℤ) → d ∈ D)
    {m : ℕ} (hm0 : 0 < m) (hm_le : m ≤ (2 * H + 1) ^ 2) :
    TwoTermCompleteResidueSystem D m ((2 * H + 1 : ℕ) : ℤ) := by
  intro r
  let B : ℤ := (2 * H + 1 : ℕ)
  have hB_pos : 0 < B := by positivity
  have hmZ_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm0
  let z : ℤ := symmetricCenter m (r : ℤ)
  have hz_range : -(m : ℤ) < 2 * z ∧ 2 * z ≤ (m : ℤ) :=
    symmetricCenter_range (by positivity) (by exact_mod_cast r.isLt)
  have hz_abs : 2 * |z| ≤ (m : ℤ) := by
    rcases abs_cases z with ⟨hz1, _⟩ | ⟨hz1, _⟩ <;> linarith [hz_range.1, hz_range.2]
  have hz_bound : 2 * |z| ≤ B * B := by
    have hm_leZ : (m : ℤ) ≤ B * B := by
      have : (m : ℤ) ≤ ((2 * H + 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hm_le
      simpa [B, sq] using this
    exact le_trans hz_abs hm_leZ
  let d₀ : ℤ := ((z + (H : ℤ)) % B) - (H : ℤ)
  have hB_eq : B = 2 * (H : ℤ) + 1 := by
    dsimp [B]
  have hd₀_mod_nonneg : 0 ≤ (z + (H : ℤ)) % B := Int.emod_nonneg _ (ne_of_gt hB_pos)
  have hd₀_mod_lt : (z + (H : ℤ)) % B < 2 * (H : ℤ) + 1 := by
    rw [← hB_eq]
    exact Int.emod_lt_of_pos _ hB_pos
  have hd₀_abs : |d₀| ≤ (H : ℤ) := by
    dsimp [d₀]
    rw [abs_le]
    constructor <;> linarith
  have hd₀_mem : d₀ ∈ D := hD d₀ hd₀_abs
  have hd₀_div : B ∣ (z - d₀) := by
    have hmod : (z + (H : ℤ)) % B ≡ z + (H : ℤ) [ZMOD B] := Int.mod_modEq _ _
    rw [Int.modEq_iff_dvd] at hmod
    rcases hmod with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    dsimp [d₀]
    linarith
  let d₁ : ℤ := (z - d₀) / B
  have hz_eq : d₀ + B * d₁ = z := by
    have hmul : B * d₁ = z - d₀ := Int.mul_ediv_cancel' hd₀_div
    linarith
  have hd₁_abs : |d₁| ≤ (H : ℤ) := by
    have hBd₁ : B * |d₁| ≤ |z| + (H : ℤ) := by
      have h1 : B * d₁ = z - d₀ := by linarith
      have h2 : |B * d₁| = B * |d₁| := by rw [abs_mul, abs_of_pos hB_pos]
      rw [← h2, h1]
      have := abs_sub z d₀
      linarith
    have hB_sq : 2 * |z| ≤ (2 * (H : ℤ) + 1) ^ 2 := by
      simpa [hB_eq, sq] using hz_bound
    have hB_half : |z| ≤ 2 * (H : ℤ) * (H : ℤ) + 2 * (H : ℤ) := by
      nlinarith
    have hlt_mul : (2 * (H : ℤ) + 1) * |d₁| < (2 * (H : ℤ) + 1) * ((H : ℤ) + 1) := by
      rw [← hB_eq]
      nlinarith [hB_half, hBd₁]
    have hlt : |d₁| < (H : ℤ) + 1 :=
      lt_of_mul_lt_mul_of_nonneg_left hlt_mul (by positivity)
    omega
  have hd₁_mem : d₁ ∈ D := hD d₁ hd₁_abs
  refine ⟨d₀, hd₀_mem, d₁, hd₁_mem, ?_⟩
  rw [hz_eq]
  exact symmetricCenter_modEq m (r : ℤ)

/-- 4-GEMM modular dot-product congruence: decomposing factor arrays `a, b` as
`a i ≡ a₀ i + c * a₁ i [ZMOD m]` and `b i ≡ b₀ i + c * b₁ i [ZMOD m]` turns the
dot product modulo `m` into 4 smaller-alphabet dot products. -/
theorem two_term_dot_product_modEq {K : ℕ} (m c : ℤ)
    (a b a₀ a₁ b₀ b₁ : Fin K → ℤ)
    (ha : ∀ i, a₀ i + c * a₁ i ≡ a i [ZMOD m])
    (hb : ∀ i, b₀ i + c * b₁ i ≡ b i [ZMOD m]) :
    (∑ i : Fin K, a₀ i * b₀ i) +
        c * (∑ i : Fin K, a₀ i * b₁ i) +
        c * (∑ i : Fin K, a₁ i * b₀ i) +
        c * c * (∑ i : Fin K, a₁ i * b₁ i) ≡
      ∑ i : Fin K, a i * b i [ZMOD m] := by
  have heq :
      (∑ i : Fin K, a₀ i * b₀ i) +
          c * (∑ i : Fin K, a₀ i * b₁ i) +
          c * (∑ i : Fin K, a₁ i * b₀ i) +
          c * c * (∑ i : Fin K, a₁ i * b₁ i) =
        ∑ i : Fin K, (a₀ i + c * a₁ i) * (b₀ i + c * b₁ i) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [heq]
  exact int8_dot_product_residue_congruent m a b
    (fun i => a₀ i + c * a₁ i) (fun i => b₀ i + c * b₁ i) ha hb

/-- **Karatsuba 3-GEMM Bilinear Dot-Product Identity**: computes the 2-limb dot product
of `(a₀ + c * a₁)` and `(b₀ + c * b₁)` using 3 matrix products (`P₀, P₁, P_sum`)
instead of 4. -/
theorem karatsuba_two_limb_dot_product_exact {K : ℕ} (c : ℤ)
    (a₀ a₁ b₀ b₁ : Fin K → ℤ) :
    let P₀ : ℤ := ∑ i : Fin K, a₀ i * b₀ i
    let P₁ : ℤ := ∑ i : Fin K, a₁ i * b₁ i
    let Psum : ℤ := ∑ i : Fin K, (a₀ i + a₁ i) * (b₀ i + b₁ i)
    P₀ + c * (Psum - P₀ - P₁) + c * c * P₁ =
      ∑ i : Fin K, (a₀ i + c * a₁ i) * (b₀ i + c * b₁ i) := by
  dsimp only
  have hcross :
      (∑ i : Fin K, (a₀ i + a₁ i) * (b₀ i + b₁ i)) -
          (∑ i : Fin K, a₀ i * b₀ i) - (∑ i : Fin K, a₁ i * b₁ i) =
        ∑ i : Fin K, (a₀ i * b₁ i + a₁ i * b₀ i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hcross]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Error-free `FP32` (`2^24`) accumulator bound for signed FP4 base-13 digits
(`|d| ≤ 8`) up to inner dimension `K ≤ 2^18 = 262144`. -/
theorem fp4_base13_limb_fp32_exact {K : ℕ} (hK : K ≤ 2 ^ 18)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 8) (hb : ∀ i, |b i| ≤ 8) :
    |∑ i : Fin K, a i * b i| ≤ 2 ^ 24 := by
  have h := ozaki1_dot_product_bound K 8 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ 2 ^ 18 := by exact_mod_cast hK
  nlinarith

/-- Error-free `FP32` (`2^24`) accumulator bound for scaled FP6 E2M3 digits
(`|d| ≤ 60`) up to inner dimension `K ≤ 4660`. -/
theorem fp6_e2m3_fp32_exact {K : ℕ} (hK : K ≤ 4660)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 60) (hb : ∀ i, |b i| ≤ 60) :
    |∑ i : Fin K, a i * b i| ≤ 2 ^ 24 := by
  have h := ozaki1_dot_product_bound K 60 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ 4660 := by exact_mod_cast hK
  nlinarith

/-- Error-free `FP32` (`2^24`) accumulator bound for FP8 E4M3 integer residues
(`|d| ≤ 448`) up to tile dimension `K ≤ 64`. -/
theorem fp8_e4m3_fp32_exact {K : ℕ} (hK : K ≤ 64)
    (a b : Fin K → ℤ) (ha : ∀ i, |a i| ≤ 448) (hb : ∀ i, |b i| ≤ 448) :
    |∑ i : Fin K, a i * b i| ≤ 2 ^ 24 := by
  have h := ozaki1_dot_product_bound K 448 (by norm_num) a b ha hb
  have hK' : (K : ℤ) ≤ 64 := by exact_mod_cast hK
  nlinarith

end Base13AndMultiLimb

/-! ## 3. Verified Hybrid FP4 / FP6 / FP8 CRT Modulus Tables Clearing `2^114` -/

section HybridTables

/-- The 15 two-term FP4 base-13 `(modulus, multiplier)` pairs pairwise coprime to
`[13, 11, 9, 8, 7]` that clear `2^114` (`65` FP4 GEMMs total). -/
def fp4TwoTermModuli15 : List (ℕ × ℤ) :=
  [(157, 24), (155, 24), (151, 35), (149, 34), (139, 21),
   (137, 31), (131, 20), (127, 19), (113, 9), (109, 8),
   (107, 8), (103, 8), (101, 8), (97, 7), (89, 7)]

/-- Full 20-modulus FP4 hybrid CRT table (`5` 1-GEMM + `15` 2-term = `65` FP4 GEMMs). -/
def fp4HybridModuli20 : List ℕ :=
  fp4SingleGemmModuli ++ fp4TwoTermModuli15.map Prod.fst

theorem fp4HybridModuli20_pos : ∀ m ∈ fp4HybridModuli20, 0 < m := by decide

theorem fp4HybridModuli20_pairwise_coprime :
    fp4HybridModuli20.Pairwise Nat.Coprime := by
  decide

theorem fp4HybridModuli20_prod_gt_two_pow_114 :
    (2 ^ 114 : ℤ) < (fp4HybridModuli20.prod : ℤ) := by
  norm_num [fp4HybridModuli20, fp4SingleGemmModuli, fp4TwoTermModuli15]

private def fp4W_157 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-8, -6), (6, 0), (-6, -6), (8, 0), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-6, 1), (6, -6), (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-6, 8), (6, 1), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-8, 2), (6, 8), (-6, 2), (8, 8), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-8, -4), (6, 2), (-6, -4), (8, 2), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-6, 3), (6, -4), (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-8, -3), (6, 3), (-6, -3), (8, 3), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-6, 4), (6, -3), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, -2), (6, 4), (-6, -2), (8, 4), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-8, -8), (6, -2), (-6, -8), (8, -2), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-6, -1), (6, -8), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-6, 6), (6, -1), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-8, 0), (6, 6), (-6, 0), (8, 6), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_155 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-6, -6), (6, 0), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-8, 1), (6, -6), (-6, 1), (8, -6), (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-8, 8), (6, 1), (-6, 8), (8, 1), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-6, 2), (6, 8), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-6, -4), (6, 2), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-8, 3), (6, -4), (-6, 3), (8, -4), (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-6, -3), (6, 3), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-8, 4), (6, -3), (-6, 4), (8, -3), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-6, -2), (6, 4), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-6, -8), (6, -2), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-8, -1), (6, -8), (-6, -1), (8, -8), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-8, 6), (6, -1), (-6, 6), (8, -1), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-6, 0), (6, 6), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_151 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-6, -4), (6, 0), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-6, -8), (6, -4), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-8, 1), (6, -8), (-6, 1), (8, -8), (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-6, -3), (6, 1), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-8, 6), (6, -3), (-6, 6), (8, -3), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-6, 2), (6, 6), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-6, -2), (6, 2), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-6, -6), (6, -2), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-8, 3), (6, -6), (-6, 3), (8, -6), (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-6, -1), (6, 3), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-8, 8), (6, -1), (-6, 8), (8, -1), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-6, 4), (6, 8), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-6, 0), (6, 4), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_149 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-8, -4), (6, 0), (-6, -4), (8, 0), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-8, -8), (6, -4), (-6, -8), (8, -4), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-8, -3), (6, 1), (-6, -3), (8, 1), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-8, 2), (6, 6), (-6, 2), (8, 6), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-8, -2), (6, 2), (-6, -2), (8, 2), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-8, -6), (6, -2), (-6, -6), (8, -2), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-8, -1), (6, 3), (-6, -1), (8, 3), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-8, 4), (6, 8), (-6, 4), (8, 8), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, 0), (6, 4), (-6, 0), (8, 4), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_139 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-8, -6), (6, 0), (-6, -6), (8, 0), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-8, 2), (6, 8), (-6, 2), (8, 8), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-8, -4), (6, 2), (-6, -4), (8, 2), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-8, -3), (6, 3), (-6, -3), (8, 3), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, -2), (6, 4), (-6, -2), (8, 4), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-8, -8), (6, -2), (-6, -8), (8, -2), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-8, 0), (6, 6), (-6, 0), (8, 6), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_137 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-8, -4), (6, 0), (-6, -4), (8, 0), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-8, -8), (6, -4), (-6, -8), (8, -4), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-8, -3), (6, 1), (-6, -3), (8, 1), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-8, 2), (6, 6), (-6, 2), (8, 6), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-8, -2), (6, 2), (-6, -2), (8, 2), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-8, -6), (6, -2), (-6, -6), (8, -2), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-8, -1), (6, 3), (-6, -1), (8, 3), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-8, 4), (6, 8), (-6, 4), (8, 8), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, 0), (6, 4), (-6, 0), (8, 4), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_131 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-6, -6), (6, 0), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-6, 2), (6, 8), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-6, -4), (6, 2), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-6, -3), (6, 3), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-6, -2), (6, 4), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-6, -8), (6, -2), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-6, 0), (6, 6), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_127 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-8, -6), (6, 0), (-6, -6), (8, 0), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-8, 2), (6, 8), (-6, 2), (8, 8), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-8, -4), (6, 2), (-6, -4), (8, 2), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-8, -3), (6, 3), (-6, -3), (8, 3), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, -2), (6, 4), (-6, -2), (8, 4), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-8, -8), (6, -2), (-6, -8), (8, -2), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-8, 0), (6, 6), (-6, 0), (8, 6), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_113 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-4, 1), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-4, 2), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-4, 3), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-4, 4), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-8, 6), (6, -8), (-6, 6), (8, -8), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-8, 8), (6, -6), (-6, 8), (8, -6), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-4, -3), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-4, -2), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-4, -1), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-4, 0), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_109 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, -8), (6, 4), (-6, -8), (8, 4), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (8, -8), (6, 6), (-6, -6), (8, 6), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (8, -6), (6, 8), (-6, -4), (8, 8), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_107 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-6, -8), (6, 4), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (-6, -6), (6, 6), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (-6, -4), (6, 8), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_103 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (-3, -8), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (3, 6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (3, 8), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_101 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (4, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (4, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-6, 6), (6, -8), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-6, 8), (6, -6), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (4, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (4, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (4, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (4, -1), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_97 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (3, 4), (4, 4), (-8, -8), (6, 4), (-6, -8), (-6, 6), (-4, -8), (-3, -8), (-2, -8), (-1, -8), (0, -8), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (6, -8), (6, 6), (-6, -6), (-6, 8), (-4, -6), (-3, -6), (-2, -6), (-1, -6), (0, -6), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (6, -6), (6, 8), (-6, -4), (8, 8), (-4, -4), (-3, -4), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (-3, 0), (-2, 0), (-1, 0)]
private def fp4W_89 : List (ℤ × ℤ) := [(0, 0), (1, 0), (2, 0), (3, 0), (-3, 1), (-2, 1), (-1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (-3, 2), (-2, 2), (-1, 2), (0, 2), (1, 2), (2, 2), (3, 2), (-3, 3), (-2, 3), (-1, 3), (0, 3), (1, 3), (2, 3), (3, 3), (-3, 4), (-2, 4), (-1, 4), (0, 4), (1, 4), (2, 4), (-2, -8), (-1, -8), (0, -8), (1, -8), (2, -8), (3, -8), (4, -8), (-4, 6), (-3, 6), (-2, 6), (-1, 6), (0, 6), (1, 6), (2, 6), (-2, -6), (-1, -6), (0, -6), (1, -6), (2, -6), (3, -6), (4, -6), (-4, 8), (-3, 8), (-2, 8), (-1, 8), (0, 8), (1, 8), (2, 8), (-2, -4), (-1, -4), (0, -4), (1, -4), (2, -4), (3, -4), (-3, -3), (-2, -3), (-1, -3), (0, -3), (1, -3), (2, -3), (3, -3), (-3, -2), (-2, -2), (-1, -2), (0, -2), (1, -2), (2, -2), (3, -2), (-3, -1), (-2, -1), (-1, -1), (0, -1), (1, -1), (2, -1), (3, -1), (-3, 0), (-2, 0), (-1, 0)]

theorem fp4TwoTermModuli15_complete :
    ∀ mc ∈ fp4TwoTermModuli15, TwoTermCompleteResidueSystem fp4Base13Digits mc.1 mc.2 := by
  intro mc hmc
  simp only [fp4TwoTermModuli15, List.mem_cons, List.not_mem_nil, or_false] at hmc
  rcases hmc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact twoTermComplete_of_split64 fp4W_157 (by decide)
  · exact twoTermComplete_of_split64 fp4W_155 (by decide)
  · exact twoTermComplete_of_split64 fp4W_151 (by decide)
  · exact twoTermComplete_of_split64 fp4W_149 (by decide)
  · exact twoTermComplete_of_split64 fp4W_139 (by decide)
  · exact twoTermComplete_of_split64 fp4W_137 (by decide)
  · exact twoTermComplete_of_split64 fp4W_131 (by decide)
  · exact twoTermComplete_of_split64 fp4W_127 (by decide)
  · exact twoTermComplete_of_split64 fp4W_113 (by decide)
  · exact twoTermComplete_of_split64 fp4W_109 (by decide)
  · exact twoTermComplete_of_split64 fp4W_107 (by decide)
  · exact twoTermComplete_of_split64 fp4W_103 (by decide)
  · exact twoTermComplete_of_split64 fp4W_101 (by decide)
  · exact twoTermComplete_of_split64 fp4W_97 (by decide)
  · exact twoTermComplete_of_split64 fp4W_89 (by decide)

/-- **FP4 -> FP64 Hybrid CRT Exact Recovery Theorem**: exact Garner CRT recovery of
any `K ≤ 64` signed 53-bit FP64 mantissa dot product using the 20-modulus FP4 table. -/
theorem fp4HybridModuli20_exact_mantissa_dot_recovery
    {K : ℕ} (hK : K ≤ 64) (a b : Fin K → ℤ)
    (aResidue bResidue : ℕ → Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ 2 ^ 53) (hb : ∀ i, |b i| ≤ 2 ^ 53)
    (haResidue : ∀ m ∈ fp4HybridModuli20, ∀ i, aResidue m i ≡ a i [ZMOD (m : ℤ)])
    (hbResidue : ∀ m ∈ fp4HybridModuli20, ∀ i, bResidue m i ≡ b i [ZMOD (m : ℤ)]) :
    symmetricCenter fp4HybridModuli20.prod
        (garnerReconstruct fp4HybridModuli20
          (fp4HybridModuli20.map fun m =>
            (∑ i : Fin K, aResidue m i * bResidue m i) % (m : ℤ))) =
      ∑ i : Fin K, a i * b i := by
  have hdot := mantissa53_dot_product_abs_le_two_pow_112 hK a b ha hb
  have hBound : 2 * |∑ i : Fin K, a i * b i| < (fp4HybridModuli20.prod : ℤ) := by
    have h2 : 2 * |∑ i : Fin K, a i * b i| ≤ (2 ^ 114 : ℤ) := by
      have : (2 : ℤ) ^ 112 ≤ 2 ^ 113 := by norm_num
      nlinarith
    exact lt_of_le_of_lt h2 fp4HybridModuli20_prod_gt_two_pow_114
  refine ozaki_ii_garner_exact_recovery_of_residue_congruence
    fp4HybridModuli20 fp4HybridModuli20_pos fp4HybridModuli20_pairwise_coprime
    (∑ i : Fin K, a i * b i) hBound
    (fun m => ∑ i : Fin K, aResidue m i * bResidue m i) ?_
  intro m hm
  exact int8_dot_product_residue_congruent (m : ℤ) a b
    (aResidue m) (bResidue m) (haResidue m hm) (hbResidue m hm)

/-- 5 two-limb base-33 primes (`≤ 1089`) complementing `fp6E2M3SingleGemmModuli`. -/
def fp6E2M3TwoLimbModuli5 : List ℕ := [1087, 1069, 1063, 1061, 1051]

/-- 20-modulus FP6 E2M3 hybrid CRT table (`15` 1-GEMM + `5` 2-limb = `35` FP6 GEMMs). -/
def fp6E2M3HybridModuli20 : List ℕ :=
  fp6E2M3SingleGemmModuli ++ fp6E2M3TwoLimbModuli5

theorem fp6E2M3HybridModuli20_pos : ∀ m ∈ fp6E2M3HybridModuli20, 0 < m := by decide

theorem fp6E2M3HybridModuli20_pairwise_coprime :
    fp6E2M3HybridModuli20.Pairwise Nat.Coprime := by
  decide

theorem fp6E2M3HybridModuli20_prod_gt_two_pow_114 :
    (2 ^ 114 : ℤ) < (fp6E2M3HybridModuli20.prod : ℤ) := by
  norm_num [fp6E2M3HybridModuli20, fp6E2M3SingleGemmModuli, fp6E2M3TwoLimbModuli5]

theorem fp6E2M3TwoLimbModuli5_complete :
    ∀ m ∈ fp6E2M3TwoLimbModuli5, TwoTermCompleteResidueSystem fp6E2M3Scaled8 m 33 := by
  intro m hm
  have hm0 : 0 < m := by
    simp only [fp6E2M3TwoLimbModuli5, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hm_le : m ≤ (2 * 16 + 1) ^ 2 := by
    simp only [fp6E2M3TwoLimbModuli5, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> norm_num
  simpa using two_limb_complete_of_contiguous fp6E2M3Scaled8 16 fp6E2M3Scaled8_contains_sym16 hm0 hm_le

theorem fp6E2M3HybridModuli20_exact_mantissa_dot_recovery
    {K : ℕ} (hK : K ≤ 64) (a b : Fin K → ℤ)
    (aResidue bResidue : ℕ → Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ 2 ^ 53) (hb : ∀ i, |b i| ≤ 2 ^ 53)
    (haResidue : ∀ m ∈ fp6E2M3HybridModuli20, ∀ i, aResidue m i ≡ a i [ZMOD (m : ℤ)])
    (hbResidue : ∀ m ∈ fp6E2M3HybridModuli20, ∀ i, bResidue m i ≡ b i [ZMOD (m : ℤ)]) :
    symmetricCenter fp6E2M3HybridModuli20.prod
        (garnerReconstruct fp6E2M3HybridModuli20
          (fp6E2M3HybridModuli20.map fun m =>
            (∑ i : Fin K, aResidue m i * bResidue m i) % (m : ℤ))) =
      ∑ i : Fin K, a i * b i := by
  have hdot := mantissa53_dot_product_abs_le_two_pow_112 hK a b ha hb
  have hBound : 2 * |∑ i : Fin K, a i * b i| < (fp6E2M3HybridModuli20.prod : ℤ) := by
    have h2 : 2 * |∑ i : Fin K, a i * b i| ≤ (2 ^ 114 : ℤ) := by
      have : (2 : ℤ) ^ 112 ≤ 2 ^ 113 := by norm_num
      nlinarith
    exact lt_of_le_of_lt h2 fp6E2M3HybridModuli20_prod_gt_two_pow_114
  refine ozaki_ii_garner_exact_recovery_of_residue_congruence
    fp6E2M3HybridModuli20 fp6E2M3HybridModuli20_pos fp6E2M3HybridModuli20_pairwise_coprime
    (∑ i : Fin K, a i * b i) hBound
    (fun m => ∑ i : Fin K, aResidue m i * bResidue m i) ?_
  intro m hm
  exact int8_dot_product_residue_congruent (m : ℤ) a b
    (aResidue m) (bResidue m) (haResidue m hm) (hbResidue m hm)

/-- 3 two-limb base-33 primes (`≤ 1089`) complementing `fp8E4M3SingleGemmModuli`. -/
def fp8E4M3TwoLimbModuli3 : List ℕ := [1087, 1069, 1063]

/-- 21-modulus FP8 E4M3 hybrid CRT table (`18` 1-GEMM + `3` 2-limb = `30` FP8 GEMMs). -/
def fp8E4M3HybridModuli21 : List ℕ :=
  fp8E4M3SingleGemmModuli ++ fp8E4M3TwoLimbModuli3

theorem fp8E4M3HybridModuli21_pos : ∀ m ∈ fp8E4M3HybridModuli21, 0 < m := by decide

theorem fp8E4M3HybridModuli21_pairwise_coprime :
    fp8E4M3HybridModuli21.Pairwise Nat.Coprime := by
  decide

theorem fp8E4M3HybridModuli21_prod_gt_two_pow_114 :
    (2 ^ 114 : ℤ) < (fp8E4M3HybridModuli21.prod : ℤ) := by
  norm_num [fp8E4M3HybridModuli21, fp8E4M3SingleGemmModuli, fp8E4M3TwoLimbModuli3]

theorem fp8E4M3TwoLimbModuli3_complete :
    ∀ m ∈ fp8E4M3TwoLimbModuli3, TwoTermCompleteResidueSystem fp8E4M3Integers m 33 := by
  intro m hm
  have hm0 : 0 < m := by
    simp only [fp8E4M3TwoLimbModuli3, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> norm_num
  have hm_le : m ≤ (2 * 16 + 1) ^ 2 := by
    simp only [fp8E4M3TwoLimbModuli3, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> norm_num
  simpa using two_limb_complete_of_contiguous fp8E4M3Integers 16 fp8E4M3Integers_contains_sym16 hm0 hm_le

theorem fp8E4M3HybridModuli21_exact_mantissa_dot_recovery
    {K : ℕ} (hK : K ≤ 64) (a b : Fin K → ℤ)
    (aResidue bResidue : ℕ → Fin K → ℤ)
    (ha : ∀ i, |a i| ≤ 2 ^ 53) (hb : ∀ i, |b i| ≤ 2 ^ 53)
    (haResidue : ∀ m ∈ fp8E4M3HybridModuli21, ∀ i, aResidue m i ≡ a i [ZMOD (m : ℤ)])
    (hbResidue : ∀ m ∈ fp8E4M3HybridModuli21, ∀ i, bResidue m i ≡ b i [ZMOD (m : ℤ)]) :
    symmetricCenter fp8E4M3HybridModuli21.prod
        (garnerReconstruct fp8E4M3HybridModuli21
          (fp8E4M3HybridModuli21.map fun m =>
            (∑ i : Fin K, aResidue m i * bResidue m i) % (m : ℤ))) =
      ∑ i : Fin K, a i * b i := by
  have hdot := mantissa53_dot_product_abs_le_two_pow_112 hK a b ha hb
  have hBound : 2 * |∑ i : Fin K, a i * b i| < (fp8E4M3HybridModuli21.prod : ℤ) := by
    have h2 : 2 * |∑ i : Fin K, a i * b i| ≤ (2 ^ 114 : ℤ) := by
      have : (2 : ℤ) ^ 112 ≤ 2 ^ 113 := by norm_num
      nlinarith
    exact lt_of_le_of_lt h2 fp8E4M3HybridModuli21_prod_gt_two_pow_114
  refine ozaki_ii_garner_exact_recovery_of_residue_congruence
    fp8E4M3HybridModuli21 fp8E4M3HybridModuli21_pos fp8E4M3HybridModuli21_pairwise_coprime
    (∑ i : Fin K, a i * b i) hBound
    (fun m => ∑ i : Fin K, aResidue m i * bResidue m i) ?_
  intro m hm
  exact int8_dot_product_residue_congruent (m : ℤ) a b
    (aResidue m) (bResidue m) (haResidue m hm) (hbResidue m hm)

end HybridTables

/-! ## 4. Combinatorial GEMM-Count Lower Bounds (`arXiv:2609.37693`) -/

section GemmCountLowerBounds

/- A scheme is a list of ordinary `(modulus, GEMM cost)` pairs. -/

/-- Product of all moduli in a combinatorial Ozaki II scheme. -/
def schemeProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | w :: ws => w.1 * schemeProd ws

/-- Total low-precision GEMM count of a combinatorial Ozaki II scheme. -/
def schemeGemmCount : List (ℕ × ℕ) → ℕ
  | [] => 0
  | w :: ws => w.2 + schemeGemmCount ws

/-- Efficiency bound: if every way `(m, c)` satisfies `m^q ≤ B^(p*c)`, then
`(schemeProd S)^q ≤ B^(p * schemeGemmCount S)`. -/
theorem schemeProd_pow_le_of_efficiency (B p q : ℕ) :
    ∀ S : List (ℕ × ℕ),
      (∀ w ∈ S, w.1 ^ q ≤ B ^ (p * w.2)) →
      (schemeProd S) ^ q ≤ B ^ (p * schemeGemmCount S)
  | [], _ => by
      simp [schemeProd, schemeGemmCount]
  | w :: ws, hS => by
      have hw : w.1 ^ q ≤ B ^ (p * w.2) := hS w (by simp)
      have hws : (schemeProd ws) ^ q ≤ B ^ (p * schemeGemmCount ws) :=
        schemeProd_pow_le_of_efficiency B p q ws fun u hu => hS u (by simp [hu])
      calc
        (schemeProd (w :: ws)) ^ q
            = w.1 ^ q * (schemeProd ws) ^ q := by
                simp [schemeProd, mul_pow]
        _ ≤ B ^ (p * w.2) * B ^ (p * schemeGemmCount ws) :=
              Nat.mul_le_mul hw hws
        _ = B ^ (p * schemeGemmCount (w :: ws)) := by
              rw [← pow_add, schemeGemmCount, Nat.mul_add]

/-- **INT8 GEMM-Count Lower Bound**: any scheme where each 1-GEMM modulus is at most
`256` (`m ≤ 256 ^ c`) and whose modulus product exceeds `2^114` requires at least `15`
GEMMs, certifying `gb10Moduli15` (`15` INT8 GEMMs) as strictly optimal. -/
theorem int8_min_gemm_count_for_fp64 (S : List (ℕ × ℕ))
    (heff : ∀ w ∈ S, w.1 ≤ 256 ^ w.2)
    (hcover : 2 ^ 114 < schemeProd S) :
    15 ≤ schemeGemmCount S := by
  have hprod : schemeProd S ≤ 256 ^ schemeGemmCount S := by
    simpa using schemeProd_pow_le_of_efficiency 256 1 1 S (by simpa using heff)
  have hpow : 2 ^ 114 < 256 ^ schemeGemmCount S := lt_of_lt_of_le hcover hprod
  by_contra hlt
  have hle14 : schemeGemmCount S ≤ 14 := by omega
  have hmono : 256 ^ schemeGemmCount S ≤ 256 ^ 14 :=
    Nat.pow_le_pow_right (by norm_num) hle14
  have h256 : 256 ^ 14 < 2 ^ 114 := by norm_num
  omega

/-- **FP4 Base-13 GEMM-Count Lower Bound (`m ≤ 13 ^ c`)**: clearing `2^114` at modulus-per-GEMM
ratio `≤ 13` requires at least `31` GEMMs (`13^30 < 2^114`). -/
theorem fp4_base13_min_gemm_count_general (S : List (ℕ × ℕ))
    (heff : ∀ w ∈ S, w.1 ≤ 13 ^ w.2)
    (hcover : 2 ^ 114 < schemeProd S) :
    31 ≤ schemeGemmCount S := by
  have hprod : schemeProd S ≤ 13 ^ schemeGemmCount S := by
    simpa using schemeProd_pow_le_of_efficiency 13 1 1 S (by simpa using heff)
  have hpow : 2 ^ 114 < 13 ^ schemeGemmCount S := lt_of_lt_of_le hcover hprod
  by_contra hlt
  have hle30 : schemeGemmCount S ≤ 30 := by omega
  have hmono : 13 ^ schemeGemmCount S ≤ 13 ^ 30 :=
    Nat.pow_le_pow_right (by norm_num) hle30
  have h13 : 13 ^ 30 < 2 ^ 114 := by norm_num
  omega

/-- **Hybrid FP4 1-GEMM + 4-GEMM Combinatorial Lower Bound**: any scheme splitting into
a 1-GEMM block `S₁` of product `≤ 72072` (`5` GEMMs) and `S₂` consisting of `k` 4-GEMM
base-13 2-limb moduli each bounded by `169 = 13²` that clears `2^114` requires `14 ≤ k`
(hence at least `61 = 5 + 4 * 14` FP4 GEMMs). -/
theorem fp4_hybrid_1_and_4gemm_exact_optimality
    (S₁ S₂ : List (ℕ × ℕ))
    (h1 : schemeProd S₁ ≤ 72072)
    (h2_mod : ∀ w ∈ S₂, w.1 ≤ 169)
    (hcover : 2 ^ 114 < schemeProd S₁ * schemeProd S₂) :
    14 ≤ S₂.length ∧ 61 ≤ 5 + 4 * S₂.length := by
  have hS₂_aux : ∀ L : List (ℕ × ℕ), (∀ w ∈ L, w.1 ≤ 169) → schemeProd L ≤ 169 ^ L.length := by
    intro L hL
    induction L with
    | nil => simp [schemeProd]
    | cons w ws ih =>
        have hw : w.1 ≤ 169 := hL w (by simp)
        have hws : schemeProd ws ≤ 169 ^ ws.length := ih fun u hu => hL u (by simp [hu])
        calc
          schemeProd (w :: ws) = w.1 * schemeProd ws := rfl
          _ ≤ 169 * 169 ^ ws.length := Nat.mul_le_mul hw hws
          _ = 169 ^ (ws.length + 1) := by rw [pow_succ']
  have hS₂ : schemeProd S₂ ≤ 169 ^ S₂.length := hS₂_aux S₂ h2_mod
  have hk14 : 14 ≤ S₂.length := by
    by_contra hlt
    have hle13 : S₂.length ≤ 13 := by omega
    have hpow : 169 ^ S₂.length ≤ 169 ^ 13 := Nat.pow_le_pow_right (by norm_num) hle13
    have hprod : schemeProd S₁ * schemeProd S₂ ≤ 72072 * 169 ^ 13 :=
      Nat.mul_le_mul h1 (le_trans hS₂ hpow)
    have h72 : 72072 * 169 ^ 13 < 2 ^ 114 := by norm_num
    have hcontra : 2 ^ 114 < 72072 * 169 ^ 13 := lt_of_lt_of_le hcover hprod
    omega
  exact ⟨hk14, by omega⟩

end GemmCountLowerBounds

/-! ## 5. Dyadic Floating-Point Block Scaling & Noncommutative BLIS K-Panel Matrix Recovery -/

section DyadicAndBLISMatrix

/-- Real value of the exact dyadic pair `mantissa * 2 ^ exponent`, represented in `ℤ × ℤ`. -/
noncomputable def DyadicFP.toReal (x : ℤ × ℤ) : ℝ :=
  (x.1 : ℝ) * (2 : ℝ) ^ x.2

/-- Integer mantissa aligned to common block exponent `E ≤ x.2`. -/
def DyadicFP.shiftedMant (x : ℤ × ℤ) (E : ℤ) : ℤ :=
  x.1 * (2 : ℤ) ^ (x.2 - E).toNat

theorem DyadicFP.toReal_eq_shiftedMant {x : ℤ × ℤ} {E : ℤ} (hE : E ≤ x.2) :
    DyadicFP.toReal x = (2 : ℝ) ^ E * ((DyadicFP.shiftedMant x E : ℤ) : ℝ) := by
  have hdiff : ((x.2 - E).toNat : ℤ) = x.2 - E := Int.toNat_of_nonneg (sub_nonneg.mpr hE)
  have hexp : x.2 = E + ((x.2 - E).toNat : ℤ) := by linarith
  rw [DyadicFP.toReal, hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  unfold DyadicFP.shiftedMant
  push_cast
  ring

/-- **Exact Dyadic Block-Scaled Dot Product Identity**: scaling `a, b : Fin K → ℤ × ℤ`
to common block exponents `E_a, E_b` converts the exact real dot product into
`2^(E_a + E_b)` times an exact integer dot product `∑ A_i * B_i`. -/
theorem dyadicBlockDotProduct_eq_scaled_int_dot {K : ℕ}
    (a b : Fin K → ℤ × ℤ) (E_a E_b : ℤ)
    (ha : ∀ i, E_a ≤ (a i).2) (hb : ∀ i, E_b ≤ (b i).2) :
    (∑ i : Fin K, DyadicFP.toReal (a i) * DyadicFP.toReal (b i)) =
      (2 : ℝ) ^ (E_a + E_b) *
        ((∑ i : Fin K, DyadicFP.shiftedMant (a i) E_a *
          DyadicFP.shiftedMant (b i) E_b : ℤ) : ℝ) := by
  have hterm (i : Fin K) :
      DyadicFP.toReal (a i) * DyadicFP.toReal (b i) =
        (2 : ℝ) ^ (E_a + E_b) *
          ((DyadicFP.shiftedMant (a i) E_a * DyadicFP.shiftedMant (b i) E_b : ℤ) : ℝ) := by
    rw [DyadicFP.toReal_eq_shiftedMant (ha i), DyadicFP.toReal_eq_shiftedMant (hb i),
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  push_cast
  rfl

/-- **Exact Dyadic Ozaki Scheme II Reconstruction Theorem**: bridges real-valued dyadic
vectors `(a, b)` directly through integer CRT reconstruction over any valid modulus list `ms`
clearing `2 * |∑ A_i * B_i| < ms.prod`. -/
theorem dyadic_ozaki_ii_exact_real_dot_product {K : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (a b : Fin K → ℤ × ℤ) (E_a E_b : ℤ)
    (ha : ∀ i, E_a ≤ (a i).2) (hb : ∀ i, E_b ≤ (b i).2)
    (aResidue bResidue : ℕ → Fin K → ℤ)
    (haRes : ∀ m ∈ ms, ∀ i, aResidue m i ≡ DyadicFP.shiftedMant (a i) E_a [ZMOD (m : ℤ)])
    (hbRes : ∀ m ∈ ms, ∀ i, bResidue m i ≡ DyadicFP.shiftedMant (b i) E_b [ZMOD (m : ℤ)])
    (h_bound :
      2 * |∑ i : Fin K, DyadicFP.shiftedMant (a i) E_a *
        DyadicFP.shiftedMant (b i) E_b| < (ms.prod : ℤ)) :
    (2 : ℝ) ^ (E_a + E_b) *
        ((symmetricCenter ms.prod
          (garnerReconstruct ms
            (ms.map fun m =>
              (∑ i : Fin K, aResidue m i * bResidue m i) % (m : ℤ))) : ℤ) : ℝ) =
      ∑ i : Fin K, DyadicFP.toReal (a i) * DyadicFP.toReal (b i) := by
  have hcrt :
      symmetricCenter ms.prod
          (garnerReconstruct ms
            (ms.map fun m =>
              (∑ i : Fin K, aResidue m i * bResidue m i) % (m : ℤ))) =
        ∑ i : Fin K, DyadicFP.shiftedMant (a i) E_a *
          DyadicFP.shiftedMant (b i) E_b := by
    refine ozaki_ii_garner_exact_recovery_of_residue_congruence
      ms hpos hpair
      (∑ i : Fin K, DyadicFP.shiftedMant (a i) E_a *
        DyadicFP.shiftedMant (b i) E_b) h_bound
      (fun m => ∑ i : Fin K, aResidue m i * bResidue m i) ?_
    intro m hm
    exact int8_dot_product_residue_congruent (m : ℤ)
      (fun i => DyadicFP.shiftedMant (a i) E_a)
      (fun i => DyadicFP.shiftedMant (b i) E_b)
      (aResidue m) (bResidue m) (haRes m hm) (hbRes m hm)
  rw [hcrt, dyadicBlockDotProduct_eq_scaled_int_dot a b E_a E_b ha hb]

/-- **Noncommutative Matrix Multiplication CRT Exact Recovery**: for any matrices
`A : Matrix (Fin M) (Fin K) ℤ`, `B : Matrix (Fin K) (Fin N) ℤ`, modular factor pairs
`(A_res m, B_res m)` congruent entrywise modulo each `m ∈ ms` recover the true
noncommutative matrix product `(A * B) i j` identically via Garner CRT. -/
theorem ozaki_ii_matrix_gemm_exact_recovery {M K N : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ)
    (A_res : ℕ → Matrix (Fin M) (Fin K) ℤ)
    (B_res : ℕ → Matrix (Fin K) (Fin N) ℤ)
    (hA : ∀ m ∈ ms, ∀ i k, A_res m i k ≡ A i k [ZMOD (m : ℤ)])
    (hB : ∀ m ∈ ms, ∀ k j, B_res m k j ≡ B k j [ZMOD (m : ℤ)])
    (h_bound : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ)) (i : Fin M) (j : Fin N) :
    symmetricCenter ms.prod
        (garnerReconstruct ms
          (ms.map fun m => ((A_res m * B_res m) i j) % (m : ℤ))) =
      (A * B) i j := by
  have hmod : ∀ m ∈ ms, (A_res m * B_res m) i j ≡ (A * B) i j [ZMOD (m : ℤ)] := by
    intro m hm
    simpa [Matrix.mul_apply] using
      int8_dot_product_residue_congruent (m : ℤ) (fun k => A i k) (fun k => B k j)
        (fun k => A_res m i k) (fun k => B_res m k j) (fun k => hA m hm i k)
        (fun k => hB m hm k j)
  exact ozaki_ii_garner_exact_recovery_of_residue_congruence
    ms hpos hpair ((A * B) i j) (h_bound i j)
    (fun m => (A_res m * B_res m) i j) hmod

/-- Finite input certificate for one integer CRT matrix GEMM.  It records the
actual per-modulus factor matrices, their entrywise residue conditions, and
the output range condition needed for unique symmetric Garner recovery. -/
structure GarnerMatrixGemmCertificate {M K N : ℕ} (ms : List ℕ)
    (A : Matrix (Fin M) (Fin K) ℤ) (B : Matrix (Fin K) (Fin N) ℤ) where
  moduliPositive : ∀ m ∈ ms, 0 < m
  moduliPairwiseCoprime : ms.Pairwise Nat.Coprime
  leftResidues : ℕ → Matrix (Fin M) (Fin K) ℤ
  rightResidues : ℕ → Matrix (Fin K) (Fin N) ℤ
  leftCongruent : ∀ m ∈ ms, ∀ i k,
    leftResidues m i k ≡ A i k [ZMOD (m : ℤ)]
  rightCongruent : ∀ m ∈ ms, ∀ k j,
    rightResidues m k j ≡ B k j [ZMOD (m : ℤ)]
  outputBound : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ)

/-- The matrix produced by per-modulus integer GEMMs followed by Garner
reconstruction and symmetric centering. -/
def garnerMatrixGemm {M K N : ℕ} {ms : List ℕ}
    {A : Matrix (Fin M) (Fin K) ℤ} {B : Matrix (Fin K) (Fin N) ℤ}
    (cert : GarnerMatrixGemmCertificate ms A B) : Matrix (Fin M) (Fin N) ℤ :=
  Matrix.of fun i j =>
    symmetricCenter ms.prod
      (garnerReconstruct ms
        (ms.map fun m => ((cert.leftResidues m * cert.rightResidues m) i j) % (m : ℤ)))

/-- Under the certificate's residue and range hypotheses, the actual finite
CRT/Garner matrix computation equals integer matrix multiplication entrywise. -/
theorem garnerMatrixGemm_eq_mul {M K N : ℕ} {ms : List ℕ}
    {A : Matrix (Fin M) (Fin K) ℤ} {B : Matrix (Fin K) (Fin N) ℤ}
    (cert : GarnerMatrixGemmCertificate ms A B) :
    garnerMatrixGemm cert = A * B := by
  ext i j
  exact ozaki_ii_matrix_gemm_exact_recovery ms cert.moduliPositive
    cert.moduliPairwiseCoprime A B cert.leftResidues cert.rightResidues
    cert.leftCongruent cert.rightCongruent cert.outputBound i j

/-- **BLIS / FAMLIES K-Panel Matrix Accumulation Identity**: partitions a `P * B`
inner dimension into `P` panels of width `B`, showing exact noncommutative
associativity of panel-blocked matrix multiplication. -/
theorem blis_k_panel_matrix_mul_eq {M N P B : ℕ}
    (A : Matrix (Fin M) (Fin (P * B)) ℤ)
    (B_mat : Matrix (Fin (P * B)) (Fin N) ℤ) (i : Fin M) (j : Fin N) :
    (A * B_mat) i j =
      ∑ p : Fin P, ∑ b : Fin B,
        A i (finProdFinEquiv (p, b)) * B_mat (finProdFinEquiv (p, b)) j := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

private def testMatA : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]
private def testMatB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 1, 1]

/-- Standalone T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℤ`. -/
theorem int_matrix2_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A := by
  refine ⟨testMatA, testMatB, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
  norm_num [testMatA, testMatB, Matrix.mul_apply] at h00

private theorem noncomm_small_entry_bound (i j : Fin 2) :
    2 * |(testMatA * testMatB) i j| < (fp4HybridModuli20.prod : ℤ) := by
  have hle : 2 * |(testMatA * testMatB) i j| ≤ 4 := by
    fin_cases i <;> fin_cases j <;> decide
  exact lt_trans (lt_of_le_of_lt hle (by norm_num)) fp4HybridModuli20_prod_gt_two_pow_114

private theorem noncomm_small_entry_bound_rev (i j : Fin 2) :
    2 * |(testMatB * testMatA) i j| < (fp4HybridModuli20.prod : ℤ) := by
  have hle : 2 * |(testMatB * testMatA) i j| ≤ 4 := by
    fin_cases i <;> fin_cases j <;> decide
  exact lt_trans (lt_of_le_of_lt hle (by norm_num)) fp4HybridModuli20_prod_gt_two_pow_114

/-- Explicit T16 noncommutative witness: two `2 × 2` matrices `testMatA, testMatB` satisfying
`testMatA * testMatB ≠ testMatB * testMatA`, both recovered identically entrywise by
`fp4HybridModuli20` Garner CRT reconstruction. -/
theorem ozaki_ii_noncomm_matrix_gemm_witness :
    testMatA * testMatB ≠ testMatB * testMatA ∧
      (∀ i j,
        symmetricCenter fp4HybridModuli20.prod
          (garnerReconstruct fp4HybridModuli20
            (fp4HybridModuli20.map fun m : ℕ => ((testMatA * testMatB) i j) % (m : ℤ))) =
        (testMatA * testMatB) i j) ∧
      (∀ i j,
        symmetricCenter fp4HybridModuli20.prod
          (garnerReconstruct fp4HybridModuli20
            (fp4HybridModuli20.map fun m : ℕ => ((testMatB * testMatA) i j) % (m : ℤ))) =
        (testMatB * testMatA) i j) := by
  have hne : testMatA * testMatB ≠ testMatB * testMatA := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 0) h
    norm_num [testMatA, testMatB, Matrix.mul_apply] at h00
  refine ⟨hne, ?_, ?_⟩
  · intro i j
    exact ozaki_ii_garner_exact_recovery fp4HybridModuli20 fp4HybridModuli20_pos
      fp4HybridModuli20_pairwise_coprime _ (noncomm_small_entry_bound i j)
  · intro i j
    exact ozaki_ii_garner_exact_recovery fp4HybridModuli20 fp4HybridModuli20_pos
      fp4HybridModuli20_pairwise_coprime _ (noncomm_small_entry_bound_rev i j)

end DyadicAndBLISMatrix

end InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
