/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ArchetypeCausalPoset
import InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
import InfoGeometry.Canonical.RedLineCausalConeMonodromy
import Mathlib.Tactic

/-!
# Apex phase, breathing-screen readout, and monodromy index order

This owner formalizes three finite statements over their existing carriers:
the complex winding phase and its real imaginary-part readout, exact dyadic
floor truncation intertwining on the fixed screen of the four-vector breathing
flow, a global finite-dimensional truncation error estimate, and the integer
index order with an adjoined top. It does not identify a complex contour
integral with a physical time variable or identify the adjoined top with a
matrix.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Canonical.BreathingConeApexReadout

open InfoGeometry.Canonical.ArchetypeCausalPoset
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
open InfoGeometry.Canonical.RedLineCausalConeMonodromy
open InfoGeometry.Canonical.TimeAsWindingMonodromy3D
open InfoGeometry.Projective.KleinQuadric.DeRhamMonodromy
open Matrix

/-! ### Winding phase and the selected real readout -/

/-- The winding phase on the existing complex carrier. -/
def apexWinding (n : ℤ) : ℂ := logarithmicPhase n

/-- Selected real readout: the imaginary part of the winding phase. -/
def breathTimeStep (n : ℤ) : ℝ := (apexWinding n).im

/-- The existing logarithmic phase is `2π i n`. -/
theorem apexWinding_eq (n : ℤ) :
    apexWinding n = (n : ℂ) * (2 * Real.pi * Complex.I) := by
  rw [apexWinding, logarithmicPhase]

/-- The selected real readout is `2π n`. This definition does not assert that
the complex contour phase is itself a time parameter. -/
theorem breathTimeStep_eq (n : ℤ) : breathTimeStep n = 2 * Real.pi * n := by
  rw [breathTimeStep, apexWinding_eq]
  simp [Complex.mul_im]
  ring

/-- Normalize the real winding readout by its `2π` unit to obtain a parameter
for sampling the existing breathing matrix group. This definition supplies an
algebraic restriction map; it does not interpret the readout as physical time. -/
def normalizedBreathingParameter (n : ℤ) : ℝ :=
  breathTimeStep n / (2 * Real.pi)

/-- The normalized phase index is exactly the underlying integer as a real. -/
theorem normalizedBreathingParameter_eq (n : ℤ) :
    normalizedBreathingParameter n = (n : ℝ) := by
  rw [normalizedBreathingParameter, breathTimeStep_eq]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  field_simp [hpi]

/-- Integer winding indices sample a homomorphic discrete subgroup of the
breathing matrix group after the explicit `2π` normalization. -/
theorem breathingCone_normalizedApexIndex_add (m n : ℤ) :
    breathingCausalCone (normalizedBreathingParameter (m + n)) =
      breathingCausalCone (normalizedBreathingParameter m) *
        breathingCausalCone (normalizedBreathingParameter n) := by
  rw [normalizedBreathingParameter_eq, normalizedBreathingParameter_eq,
    normalizedBreathingParameter_eq]
  rw [Int.cast_add]
  exact breathingCone_add (m : ℝ) (n : ℝ)

/-- Normalizing the phase by `2π i` recovers the integer index. -/
theorem apexWinding_index (n : ℤ) :
    apexWinding n / (2 * Real.pi * Complex.I) = (n : ℂ) := by
  rw [apexWinding_eq]
  have hb : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by norm_num
  field_simp [hb]

/-! ### Dyadic floor readout on the fixed screen -/

/-- Floor truncation at dyadic resolution `k`. For negative reals this rounds
toward negative infinity, as specified by `Int.floor`. -/
def truncBit (k : ℕ) (x : ℝ) : ℝ :=
  (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k

/-- Dyadic dilation shifts the observation resolution: scaling the signal by
`2^m` at resolution `k` is exactly equivalent to observing it at resolution
`k + m` and then applying the same scale. This is the scale-aware covariance
law; same-resolution equivariance is false in general. -/
theorem truncBit_dyadic_scale (k m : ℕ) (x : ℝ) :
    truncBit k ((2 : ℝ) ^ m * x) =
      (2 : ℝ) ^ m * truncBit (k + m) x := by
  unfold truncBit
  have harg : ((2 : ℝ) ^ m * x) * (2 : ℝ) ^ k =
      x * (2 : ℝ) ^ (k + m) := by
    rw [pow_add]
    ring
  rw [harg, pow_add]
  have hpow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow, hpowk]

/-- The reciprocal dyadic scaling law for a contracting signal. -/
theorem truncBit_reciprocal_dyadic_scale (k m : ℕ) (x : ℝ) :
    truncBit (k + m) (x / (2 : ℝ) ^ m) =
      truncBit k x / (2 : ℝ) ^ m := by
  unfold truncBit
  have harg : (x / (2 : ℝ) ^ m) * (2 : ℝ) ^ (k + m) =
      x * (2 : ℝ) ^ k := by
    rw [pow_add]
    have hpow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [hpow]
  rw [harg, pow_add]
  have hpow : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpowk : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp [hpow, hpowk]

/-- Integer index of the dyadic bin containing `x` at resolution `k`. For
nonnegative inputs its binary digits are the quantized prefix digits; for
negative inputs it remains the signed floor-bin index. -/
def dyadicBinIndex (k : ℕ) (x : ℝ) : ℤ :=
  Int.floor (x * (2 : ℝ) ^ k)

/-- The coarse-resolution prefix of a finer signed dyadic bin index. -/
def dyadicCoarseBinPrefix (j k : ℕ) (x : ℝ) : ℤ :=
  dyadicBinIndex k x / (2 ^ (k - j) : ℕ)

/-- Integer prefix law: discarding the `k-j` newly resolved low-order binary
places from the fine bin index recovers the bin index at resolution `j`.
This makes the retained-prefix assertion precise on dyadic bins. -/
theorem dyadicBinIndex_coarse_prefix (j k : ℕ) (hjk : j ≤ k) (x : ℝ) :
    dyadicCoarseBinPrefix j k x = dyadicBinIndex j x := by
  let d : ℕ := 2 ^ (k - j)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * d := by
    have hsplit : j + (k - j) = k := Nat.add_sub_of_le hjk
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ (j + (k - j)) := by rw [hsplit]
      _ = (2 : ℝ) ^ j * d := by simp [d, pow_add, Nat.cast_pow]
  have hratio : x * (2 : ℝ) ^ k / d = x * (2 : ℝ) ^ j := by
    rw [hpow]
    field_simp [hdpos.ne']
  change Int.floor (x * (2 : ℝ) ^ k) / d =
    Int.floor (x * (2 : ℝ) ^ j)
  calc
    Int.floor (x * (2 : ℝ) ^ k) / d =
        Int.floor (x * (2 : ℝ) ^ k / d) := by
          symm
          exact Int.floor_div_natCast _ _
    _ = Int.floor (x * (2 : ℝ) ^ j) := by rw [hratio]

theorem truncBit_le (k : ℕ) (x : ℝ) : truncBit k x ≤ x := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp [truncBit]
  rw [div_le_iff₀ hp]
  exact Int.floor_le _

/-- The scalar floor readout has error in `[0, 2⁻ᵏ)`. This is a scalar
estimate; no operator-norm estimate for the four-vector flow is asserted. -/
theorem truncBit_error_bound (k : ℕ) (x : ℝ) :
    0 ≤ x - truncBit k x ∧ x - truncBit k x < 1 / (2 : ℝ) ^ k := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  let a : ℝ := (2 : ℝ) ^ k
  have hfloor : x * a < (Int.floor (x * a) : ℝ) + 1 := by
    have hz : Int.floor (x * a) < Int.floor (x * a) + 1 := by omega
    simpa only [Int.cast_add, Int.cast_one] using (Int.floor_lt).1 hz
  have hscaled : x < ((Int.floor (x * a) : ℝ) + 1) / a :=
    (lt_div_iff₀ (by dsimp [a]; exact hp)).2 hfloor
  have hsplit : ((Int.floor (x * a) : ℝ) + 1) / a =
      (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k +
        1 / (2 : ℝ) ^ k := by
    dsimp [a]
    ring
  have hfinal : x < (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k +
      1 / (2 : ℝ) ^ k := by
    calc
      x < ((Int.floor (x * a) : ℝ) + 1) / a := hscaled
      _ = (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k +
          1 / (2 : ℝ) ^ k := hsplit
  refine ⟨sub_nonneg.mpr (truncBit_le k x), ?_⟩
  dsimp [truncBit]
  linarith

/-- The absolute scalar truncation error is at most one dyadic cell. -/
theorem truncBit_abs_error_le (k : ℕ) (x : ℝ) :
    |truncBit k x - x| ≤ 1 / (2 : ℝ) ^ k := by
  have h := truncBit_error_bound k x
  rw [abs_of_nonpos (sub_nonpos.mpr (truncBit_le k x))]
  linarith

theorem truncBit_zero (k : ℕ) : truncBit k 0 = 0 := by
  unfold truncBit
  rw [zero_mul, Int.floor_zero, Int.cast_zero, zero_div]

/-- At a fixed resolution, floor truncation is idempotent. -/
theorem truncBit_idem (k : ℕ) (x : ℝ) :
    truncBit k (truncBit k x) = truncBit k x := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  dsimp [truncBit]
  rw [show (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k *
      (2 : ℝ) ^ k = (Int.floor (x * (2 : ℝ) ^ k) : ℝ) by
    rw [div_mul_cancel₀ _ hp.ne']]
  rw [Int.floor_intCast]

/-- Refining the dyadic resolution preserves every coarser truncation. This is
the precise integer-bin stability statement for the real readout; it does not
assign a separate floating-point `MSB` encoding to real numbers. -/
theorem truncBit_coarse_after_fine (j k : ℕ) (hjk : j ≤ k) (x : ℝ) :
    truncBit j (truncBit k x) = truncBit j x := by
  let d : ℕ := 2 ^ (k - j)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * d := by
    have hsplit : j + (k - j) = k := Nat.add_sub_of_le hjk
    calc
      (2 : ℝ) ^ k = (2 : ℝ) ^ (j + (k - j)) := by rw [hsplit]
      _ = (2 : ℝ) ^ j * d := by simp [d, pow_add, Nat.cast_pow]
  have hratio : x * (2 : ℝ) ^ k / d = x * (2 : ℝ) ^ j := by
    rw [hpow]
    field_simp [hdpos.ne']
  have hfloor_ratio :
      Int.floor (x * (2 : ℝ) ^ k) / d = Int.floor (x * (2 : ℝ) ^ j) := by
    calc
      Int.floor (x * (2 : ℝ) ^ k) / d =
          Int.floor (x * (2 : ℝ) ^ k / d) := by
            symm
            exact Int.floor_div_natCast _ _
      _ = Int.floor (x * (2 : ℝ) ^ j) := by rw [hratio]
  have hscaled :
      ((Int.floor (x * (2 : ℝ) ^ k) : ℝ) / (2 : ℝ) ^ k) *
          (2 : ℝ) ^ j = (Int.floor (x * (2 : ℝ) ^ k) : ℝ) / d := by
    rw [hpow]
    field_simp [hdpos.ne']
  unfold truncBit
  rw [hscaled, Int.floor_div_natCast, Int.floor_intCast, hfloor_ratio]

/-- Refining resolution never decreases the floor readout, including for
negative inputs because the convention is floor toward negative infinity. -/
theorem truncBit_resolution_monotone (j k : ℕ) (hjk : j ≤ k) (x : ℝ) :
    truncBit j x ≤ truncBit k x := by
  have hcoarse := truncBit_coarse_after_fine j k hjk x
  have hle := truncBit_le j (truncBit k x)
  rw [hcoarse] at hle
  exact hle

/-- Coordinatewise floor truncation on the four-vector carrier. -/
def truncBitVec (k : ℕ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i => truncBit k (v i)

/-- Coarse dyadic prefixes are exactly retained by every finer componentwise
readout. This is stated as equality of the coarse quantized value. -/
theorem truncBitVec_prefix_retained (j k : ℕ) (hjk : j ≤ k)
    (v : Fin 4 → ℝ) :
    truncBitVec j (truncBitVec k v) = truncBitVec j v := by
  funext i
  exact truncBit_coarse_after_fine j k hjk (v i)

/-- The sup norm error of coordinatewise truncation is bounded by one dyadic
cell. -/
theorem truncBitVec_error_norm (k : ℕ) (v : Fin 4 → ℝ) :
    ‖truncBitVec k v - v‖ ≤ 1 / (2 : ℝ) ^ k := by
  have hδ : 0 ≤ 1 / (2 : ℝ) ^ k := by positivity
  apply (pi_norm_le_iff_of_nonneg hδ).2
  intro i
  rw [Real.norm_eq_abs]
  exact truncBit_abs_error_le k (v i)

/-- Sum of absolute matrix coefficients, used as an explicit finite operator
bound for the coordinate sup norm. -/
def matrixAbsMass (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i, ∑ j, |M i j|

/-- A matrix-vector product is bounded in sup norm by the total absolute
coefficient mass times the input sup norm. -/
theorem matrix_mulVec_norm_le_absMass (M : Matrix (Fin 4) (Fin 4) ℝ)
    (v : Fin 4 → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hv : ∀ j, |v j| ≤ δ) :
    ‖M.mulVec v‖ ≤ matrixAbsMass M * δ := by
  have hM : 0 ≤ matrixAbsMass M := by
    unfold matrixAbsMass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM hδ)).2
  intro i
  rw [Real.norm_eq_abs, Matrix.mulVec_apply_eq_sum]
  have hrow : |∑ j, M i j * v j| ≤ δ * ∑ j, |M i j| := by
    calc
      |∑ j, M i j * v j| ≤ ∑ j, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j, |M i j| * |v j| := by simp [abs_mul]
      _ ≤ ∑ j, |M i j| * δ := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ = δ * ∑ j, |M i j| := by
        calc
          _ = (∑ j, |M i j|) * δ := by rw [Finset.sum_mul]
          _ = δ * ∑ j, |M i j| := mul_comm _ _
  have hrow_le : ∑ j, |M i j| ≤ matrixAbsMass M := by
    unfold matrixAbsMass
    exact Finset.single_le_sum
      (f := fun a : Fin 4 => ∑ b : Fin 4, |M a b|) (s := Finset.univ)
      (fun a ha => Finset.sum_nonneg fun b hb => abs_nonneg (M a b))
      (Finset.mem_univ i)
  calc
    |∑ j, M i j * v j| ≤ δ * ∑ j, |M i j| := hrow
    _ ≤ δ * matrixAbsMass M := mul_le_mul_of_nonneg_left hrow_le hδ
    _ = matrixAbsMass M * δ := mul_comm _ _

/-- Global off-screen estimate for the failure of same-resolution truncation
to commute with a finite matrix action. The constant is explicit and depends
on the matrix only; for the breathing flow it yields a bound of the form
`C(s) * 2⁻ᵏ` for every four-vector. -/
theorem truncBitVec_matrix_intertwining_error (k : ℕ)
    (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) :
    ‖truncBitVec k (M.mulVec v) - M.mulVec (truncBitVec k v)‖ ≤
      (1 + matrixAbsMass M) * (1 / (2 : ℝ) ^ k) := by
  let δ : ℝ := 1 / (2 : ℝ) ^ k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hv : ∀ j, |(v - truncBitVec k v) j| ≤ δ := by
    intro j
    change |v j - truncBit k (v j)| ≤ δ
    have h := truncBit_error_bound k (v j)
    dsimp [δ]
    rw [abs_of_nonneg h.1]
    exact h.2.le
  have hfirst : ‖truncBitVec k (M.mulVec v) - M.mulVec v‖ ≤ δ := by
    exact truncBitVec_error_norm k (M.mulVec v)
  have hsecond : ‖M.mulVec (v - truncBitVec k v)‖ ≤ matrixAbsMass M * δ :=
    matrix_mulVec_norm_le_absMass M _ δ hδ hv
  have hdecomp :
      truncBitVec k (M.mulVec v) - M.mulVec (truncBitVec k v) =
        (truncBitVec k (M.mulVec v) - M.mulVec v) +
          M.mulVec (v - truncBitVec k v) := by
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]
    ring
  rw [hdecomp]
  calc
    ‖(truncBitVec k (M.mulVec v) - M.mulVec v) +
        M.mulVec (v - truncBitVec k v)‖ ≤
        ‖truncBitVec k (M.mulVec v) - M.mulVec v‖ +
          ‖M.mulVec (v - truncBitVec k v)‖ := norm_add_le _ _
    _ ≤ δ + matrixAbsMass M * δ := add_le_add hfirst hsecond
    _ = (1 + matrixAbsMass M) * (1 / (2 : ℝ) ^ k) := by dsimp [δ]; ring

/-- The repository's screen range is characterized by its two zero
longitudinal coordinates. -/
theorem mem_range_P0_iff (v : Fin 4 → ℝ) :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ v 0 = 0 ∧ v 3 = 0 := by
  rw [horizon_screen_range_iff_boost_kernel,
    horizon_screen_boost_kernel_iff_coordinates]

/-- Coordinatewise truncation preserves the screen because it fixes zero. -/
theorem truncBitVec_mem_range_P0 (k : ℕ) {v : Fin 4 → ℝ}
    (hv : v ∈ LinearMap.range (Matrix.toLin' P0)) :
    truncBitVec k v ∈ LinearMap.range (Matrix.toLin' P0) := by
  rw [mem_range_P0_iff] at hv ⊢
  obtain ⟨h0, h3⟩ := hv
  constructor
  · change truncBit k (v 0) = 0
    rw [h0, truncBit_zero]
  · change truncBit k (v 3) = 0
    rw [h3, truncBit_zero]

/-- Exact intertwining on the fixed screen only. The theorem makes no claim of
same-resolution equivariance away from `range P0`. -/
theorem truncBitVec_intertwine_screen (s : ℝ) (k : ℕ)
    {v : Fin 4 → ℝ} (hv : v ∈ LinearMap.range (Matrix.toLin' P0)) :
    truncBitVec k ((breathingCausalCone s).mulVec v) =
      (breathingCausalCone s).mulVec (truncBitVec k v) := by
  rw [breathingCone_screen_fixed hv s,
    breathingCone_screen_fixed (truncBitVec_mem_range_P0 k hv) s]

/-! ### Correct monodromy index carrier -/

/-- The integer-indexed chain with one adjoined top element. -/
@[reducible] def MonodromyPoset := WithTop ℤ

theorem monodromy_succ_lt (n : ℤ) :
    (n : MonodromyPoset) < (n + 1 : ℤ) := by
  exact_mod_cast (by linarith : n < n + 1)

end InfoGeometry.Canonical.BreathingConeApexReadout
