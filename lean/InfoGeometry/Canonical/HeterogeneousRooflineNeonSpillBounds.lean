/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic

namespace InfoGeometry.Canonical.HeterogeneousRooflineNeonSpillBounds

/-!
# Heterogeneous CPU–GPU Roofline Crossover & AArch64 NEON Register-Spill Bounds

Formalizes the two hardware-dispatch laws discovered during optimization of the
GB10 Cortex-X925 (`FP64 8×6 NEON`) + Blackwell GPU (`Ozaki2CRT`) GEMM dispatcher:

1. **`HeterogeneousDispatch`**:
   - Latency-plus-throughput wall-time model `gemmWallTime α P N = α + 2 N³ / P`,
   - Exact crossover problem-size cube `N_c³ = (α_g - α_c) / (2 * (1 / P_c - 1 / P_g))`,
   - Strict CPU superiority below crossover, exact tie at crossover, GPU superiority above crossover,
   - Universal envelope dominance of `heteroDispatchTime = min T_cpu T_gpu`.

2. **`AArch64NeonRegisterBudget`**:
   - 32-vector-register budget law for an `mr × nr` FP64 NEON microkernel with `u×` k-unroll:
     `neonFP64RegDemand mr nr u = (mr / 2) * nr + u * (mr / 2 + (nr + 1) / 2)`,
   - Exact no-spill theorem at `8×6, u = 1` (`31 ≤ 32`),
   - Exact register-spill theorem at `8×6, u = 2` (`38 > 32`),
   - Strict monotonicity of register pressure in k-unroll depth `u`.
-/

section HeterogeneousDispatch

/-- Affine latency-plus-compute GEMM wall-time model `α + 2 * N³ / P`. -/
noncomputable def gemmWallTime (α P N : ℝ) : ℝ :=
  α + 2 * N ^ 3 / P

/-- Exact critical matrix-size cube `N_c³` where CPU and GPU GEMM wall times cross. -/
noncomputable def heteroCrossoverCube (α_c α_g P_c P_g : ℝ) : ℝ :=
  (α_g - α_c) / (2 * (1 / P_c - 1 / P_g))

private theorem inv_sub_inv_pos {P_c P_g : ℝ} (hPc : 0 < P_c) (hP : P_c < P_g) :
    0 < 1 / P_c - 1 / P_g := by
  have hPg : 0 < P_g := lt_trans hPc hP
  have hdiff : 1 / P_c - 1 / P_g = (P_g - P_c) / (P_c * P_g) := by
    field_simp [hPc.ne', hPg.ne']
  rw [hdiff]
  exact div_pos (sub_pos.mpr hP) (mul_pos hPc hPg)

private theorem wallTime_diff_eq {α_c α_g P_c P_g N : ℝ} (hPc : 0 < P_c) (hP : P_c < P_g) :
    gemmWallTime α_g P_g N - gemmWallTime α_c P_c N =
      2 * (1 / P_c - 1 / P_g) * (heteroCrossoverCube α_c α_g P_c P_g - N ^ 3) := by
  have hPg : 0 < P_g := lt_trans hPc hP
  have hinv_ne : 1 / P_c - 1 / P_g ≠ 0 := (inv_sub_inv_pos hPc hP).ne'
  unfold gemmWallTime heteroCrossoverCube
  field_simp [hPc.ne', hPg.ne', hinv_ne]
  ring

/--
When the offload latency `α_g > α_c` and the accelerator throughput `P_g > P_c`,
the CPU/GPU crossover cube `N_c³` is strictly positive.
-/
theorem heteroCrossoverCube_pos {α_c α_g P_c P_g : ℝ}
    (hα : α_c < α_g) (hPc : 0 < P_c) (hP : P_c < P_g) :
    0 < heteroCrossoverCube α_c α_g P_c P_g := by
  unfold heteroCrossoverCube
  exact div_pos (sub_pos.mpr hα) (mul_pos (by norm_num) (inv_sub_inv_pos hPc hP))

/-- Below the crossover cube (`N³ < N_c³`), the host CPU strictly beats GPU dispatch. -/
theorem cpu_faster_below_crossover {α_c α_g P_c P_g N : ℝ}
    (hPc : 0 < P_c) (hP : P_c < P_g) (hN : N ^ 3 < heteroCrossoverCube α_c α_g P_c P_g) :
    gemmWallTime α_c P_c N < gemmWallTime α_g P_g N := by
  have hslope : 0 < 2 * (1 / P_c - 1 / P_g) := mul_pos (by norm_num) (inv_sub_inv_pos hPc hP)
  have hdiff : 0 < gemmWallTime α_g P_g N - gemmWallTime α_c P_c N := by
    rw [wallTime_diff_eq hPc hP]
    exact mul_pos hslope (sub_pos.mpr hN)
  linarith

/-- At the exact crossover cube (`N³ = N_c³`), host CPU and GPU dispatch achieve equal runtime. -/
theorem equal_at_crossover {α_c α_g P_c P_g N : ℝ}
    (hPc : 0 < P_c) (hP : P_c < P_g) (hN : N ^ 3 = heteroCrossoverCube α_c α_g P_c P_g) :
    gemmWallTime α_c P_c N = gemmWallTime α_g P_g N := by
  have hdiff : gemmWallTime α_g P_g N - gemmWallTime α_c P_c N = 0 := by
    rw [wallTime_diff_eq hPc hP, hN, sub_self, mul_zero]
  linarith

/-- Above the crossover cube (`N_c³ < N³`), GPU dispatch strictly beats the host CPU. -/
theorem gpu_faster_above_crossover {α_c α_g P_c P_g N : ℝ}
    (hPc : 0 < P_c) (hP : P_c < P_g) (hN : heteroCrossoverCube α_c α_g P_c P_g < N ^ 3) :
    gemmWallTime α_g P_g N < gemmWallTime α_c P_c N := by
  have hslope : 0 < 2 * (1 / P_c - 1 / P_g) := mul_pos (by norm_num) (inv_sub_inv_pos hPc hP)
  have hdiff : gemmWallTime α_g P_g N - gemmWallTime α_c P_c N < 0 := by
    rw [wallTime_diff_eq hPc hP]
    exact mul_neg_of_pos_of_neg hslope (sub_neg.mpr hN)
  linarith

/-- Heterogeneous dispatcher selecting the faster backend at each matrix dimension `N`. -/
noncomputable def heteroDispatchTime (α_c α_g P_c P_g N : ℝ) : ℝ :=
  min (gemmWallTime α_c P_c N) (gemmWallTime α_g P_g N)

/-- Heterogeneous dispatch latency never exceeds either the CPU-only or GPU-only wall time. -/
theorem heteroDispatchTime_le_both (α_c α_g P_c P_g N : ℝ) :
    heteroDispatchTime α_c α_g P_c P_g N ≤ gemmWallTime α_c P_c N ∧
      heteroDispatchTime α_c α_g P_c P_g N ≤ gemmWallTime α_g P_g N := by
  unfold heteroDispatchTime
  exact ⟨min_le_left _ _, min_le_right _ _⟩

end HeterogeneousDispatch

section AArch64NeonRegisterBudget

/--
AArch64 128-bit NEON register demand for an `mr × nr` FP64 outer-product microkernel
(2 FP64 elements per vector register) with `u`-way `k`-unrolled input staging.
-/
def neonFP64RegDemand (mr nr u : ℕ) : ℕ :=
  (mr / 2) * nr + u * (mr / 2 + (nr + 1) / 2)

/-- Zero-spill `8×6` FP64 NEON microkernel at `1×` k-unroll uses `31 ≤ 32` registers. -/
theorem x925_8x6_unroll1_no_spill :
    neonFP64RegDemand 8 6 1 = 31 ∧ neonFP64RegDemand 8 6 1 ≤ 32 := by
  unfold neonFP64RegDemand
  norm_num

/-- Doubling to a `2×` k-unroll on `8×6` requires `38 > 32` registers, forcing L1 stack spills. -/
theorem x925_8x6_unroll2_spills :
    neonFP64RegDemand 8 6 2 = 38 ∧ 32 < neonFP64RegDemand 8 6 2 := by
  unfold neonFP64RegDemand
  norm_num

/-- Register demand grows strictly with `k`-unroll depth `u` for any nontrivial `mr ≥ 2`. -/
theorem neonFP64RegDemand_strictMono_unroll {mr nr u₁ u₂ : ℕ}
    (hmr : 2 ≤ mr) (hu : u₁ < u₂) :
    neonFP64RegDemand mr nr u₁ < neonFP64RegDemand mr nr u₂ := by
  have hstep : 0 < mr / 2 := Nat.div_pos hmr (by norm_num)
  have hwidth : 0 < mr / 2 + (nr + 1) / 2 := Nat.add_pos_left hstep _
  unfold neonFP64RegDemand
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hu hwidth) _

end AArch64NeonRegisterBudget

end InfoGeometry.Canonical.HeterogeneousRooflineNeonSpillBounds
