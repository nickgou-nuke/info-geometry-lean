/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# GB10 Unified-Memory Ozaki-II Roofline, Symmetry-Block FLOP Scaling, and Dual-Path Drazin Conditioning

Zero-structure rational arithmetic formalization of the three performance and numerical
laws governing the GB10 (`sm_121`, `128 GiB` LPDDR5x @ `273 GB/s`, `250 TOPS` INT8)
symmetry-adapted Grassmannian and generalized-inverse solvers:

1. **Roofline Knee (`RooflineIntensity`):**
   With `S` Ozaki-II CRT moduli, `bytesPerElem S := 24 + 6 * S` and arithmetic intensity
   `ozakiArithmeticIntensity S N := (2 * S * N) / (24 + 6 * S)` crosses the GB10 machine
   balance `250000 / 273 ≈ 915.75 Ops/Byte` at `N ≥ 3480` (`S = 15`) and `N ≥ 3435` (`S = 16`).
2. **Symmetry-Block Speedup (`SymmetryBlockReduction`):**
   Block-diagonalizing an `N × N` dense GEMM into `k` symmetry sectors reduces total
   FLOPs by `k²` (`4×`, `16×`, `64×` for `k = 2, 4, 8`).
3. **Dual-Path Drazin Conditioning (`DrazinConditionScaling`):**
   Cline–Campbell–Meyer powering `A^(2k+1)` inflates effective Newton–Schulz conditioning
   over direct Schulz by a factor `κ^(4k)` (at `κ = 20, k = 1`, `κ³ = 8000` and ratio `160000`),
   explaining why symmetric PSD Hill–Wheeler norm kernels use Direct Schulz–Drazin while
   non-normal Jordan operators use Cline–Campbell–Meyer.
-/

namespace InfoGeometry.Canonical.OzakiRooflineSymmetryBlockBounds

section RooflineIntensity

/-- GB10 LPDDR5x unified-memory bandwidth in `10^9 Bytes/s`. -/
def gb10BandwidthGBs : ℚ := 273

/-- GB10 dense INT8 Tensor-Core peak throughput in `10^12 Ops/s`. -/
def gb10Int8PeakTOPS : ℚ := 250

/-- GB10 machine balance `B_m = 250e12 / 273e9 = 250000 / 273` Ops/Byte. -/
def gb10MachineBalance : ℚ := (gb10Int8PeakTOPS * 1000) / gb10BandwidthGBs

theorem gb10MachineBalance_bounds :
    (915 : ℚ) < gb10MachineBalance ∧ gb10MachineBalance < 916 := by
  unfold gb10MachineBalance gb10Int8PeakTOPS gb10BandwidthGBs
  constructor <;> norm_num

/-- Unified-memory traffic per output element for `S`-modulus Ozaki-II CRT GEMM. -/
def bytesPerElem (S : ℚ) : ℚ := 24 + 6 * S

/-- Arithmetic intensity (Ops/Byte) of square `N × N` Ozaki-II GEMM with `S` moduli. -/
def ozakiArithmeticIntensity (S N : ℚ) : ℚ :=
  (2 * S * N) / bytesPerElem S

/-- Strictly sublinear overhead keeps Ozaki-II arithmetic intensity strictly below `N / 3`. -/
theorem ozakiIntensity_lt_div_three {S N : ℚ} (hS : 0 < S) (hN : 0 < N) :
    ozakiArithmeticIntensity S N < N / 3 := by
  unfold ozakiArithmeticIntensity bytesPerElem
  have hden : 0 < 24 + 6 * S := by linarith [hS]
  have hpos : 0 < 24 * N := mul_pos (by norm_num) hN
  rw [div_lt_div_iff₀ hden (by norm_num)]
  have hexp : N * (24 + 6 * S) = 24 * N + (2 * S * N) * 3 := by ring
  rw [hexp]
  linarith [hpos]

/-- With `S = 15` CRT moduli, GB10 crosses the compute roofline knee by `N ≥ 3480`. -/
theorem gb10_ozaki15_compute_bound {N : ℚ} (hN : 3480 ≤ N) :
    gb10MachineBalance < ozakiArithmeticIntensity 15 N := by
  unfold gb10MachineBalance gb10Int8PeakTOPS gb10BandwidthGBs
  unfold ozakiArithmeticIntensity bytesPerElem
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith [hN]

/-- With `S = 16` CRT moduli, GB10 crosses the compute roofline knee by `N ≥ 3435`. -/
theorem gb10_ozaki16_compute_bound {N : ℚ} (hN : 3435 ≤ N) :
    gb10MachineBalance < ozakiArithmeticIntensity 16 N := by
  unfold gb10MachineBalance gb10Int8PeakTOPS gb10BandwidthGBs
  unfold ozakiArithmeticIntensity bytesPerElem
  rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]
  linarith [hN]

/-- Benchmark size `N = 4096` sits deep inside the compute-bound regime for both `S = 15, 16`. -/
theorem gb10_ozaki_n4096_compute_bound :
    gb10MachineBalance < ozakiArithmeticIntensity 15 4096 ∧
      gb10MachineBalance < ozakiArithmeticIntensity 16 4096 :=
  ⟨gb10_ozaki15_compute_bound (by norm_num), gb10_ozaki16_compute_bound (by norm_num)⟩

end RooflineIntensity

section SymmetryBlockReduction

/-- Dense `N × N` matrix multiplication FLOP count (`2 N³`). -/
def denseGemmFlops (N : ℚ) : ℚ := 2 * N ^ 3

/-- Total FLOP count across `k` equal symmetry-adapted `(N/k) × (N/k)` dense sectors. -/
def blockDiagGemmFlops (k N : ℚ) : ℚ := k * (2 * (N / k) ^ 3)

/-- Symmetry block-diagonalization into `k` sectors reduces dense `O(N³)` cost by `k²`. -/
theorem blockDiagGemmFlops_eq_div_sq {k N : ℚ} (hk : k ≠ 0) :
    blockDiagGemmFlops k N = denseGemmFlops N / k ^ 2 := by
  unfold blockDiagGemmFlops denseGemmFlops
  field_simp [hk]

theorem parity_2_sector_reduction (N : ℚ) :
    blockDiagGemmFlops 2 N = denseGemmFlops N / 4 := by
  rw [blockDiagGemmFlops_eq_div_sq (by norm_num)]
  norm_num

theorem parity_signature_4_sector_reduction (N : ℚ) :
    blockDiagGemmFlops 4 N = denseGemmFlops N / 16 := by
  rw [blockDiagGemmFlops_eq_div_sq (by norm_num)]
  norm_num

theorem d2h_8_sector_reduction (N : ℚ) :
    blockDiagGemmFlops 8 N = denseGemmFlops N / 64 := by
  rw [blockDiagGemmFlops_eq_div_sq (by norm_num)]
  norm_num

end SymmetryBlockReduction

section DrazinConditionScaling

private lemma rat_pow_strictMono {κ : ℚ} (hκ : 1 < κ) :
    ∀ {a b : ℕ}, a < b → κ ^ a < κ ^ b
  | a, 0, hab => absurd hab (Nat.not_lt_zero a)
  | a, b + 1, hab => by
      have hb_pos : 0 < κ ^ b := pow_pos (by linarith [hκ]) b
      have hstep : κ ^ b < κ ^ (b + 1) := by
        rw [pow_succ]
        have hmul : κ ^ b * 1 < κ ^ b * κ := mul_lt_mul_of_pos_left hκ hb_pos
        simpa using hmul
      by_cases h : a = b
      · subst h
        exact hstep
      · have hlt : a < b := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hab) h
        exact lt_trans (rat_pow_strictMono hκ hlt) hstep

/-- For `κ > 1` and `k ≥ 1`, Cline–Campbell–Meyer's `(2k+1)`-power exceeds `κ²`. -/
theorem cline_power_cond_gt_sq {κ : ℚ} {k : ℕ} (hκ : 1 < κ) (hk : 1 ≤ k) :
    κ ^ 2 < κ ^ (2 * k + 1) := by
  have h2 : 2 ≤ 2 * k := Nat.mul_le_mul_left 2 hk
  have hlt : 2 < 2 * k + 1 := Nat.lt_succ_of_le h2
  exact rat_pow_strictMono hκ hlt

/-- Ratio of Cline–Campbell–Meyer normal-equation conditioning `(κ^(2k+1))²` to direct Schulz `κ²`. -/
theorem cline_schulz_cond_ratio {κ : ℚ} (hκ : κ ≠ 0) (k : ℕ) :
    (κ ^ (2 * k + 1)) ^ 2 / κ ^ 2 = κ ^ (4 * k) := by
  have hk2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  rw [← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by ring, pow_add,
      mul_div_cancel_right₀ _ hk2]

/-- At `κ = 20, k = 1`, `κ³ = 8000` and normal-equation conditioning inflates by `160000×`. -/
theorem kappa20_k1_blowup :
    (20 : ℚ) ^ 3 = 8000 ∧ (20 : ℚ) ^ 6 / (20 : ℚ) ^ 2 = 160000 := by
  constructor <;> norm_num

end DrazinConditionScaling

end InfoGeometry.Canonical.OzakiRooflineSymmetryBlockBounds
