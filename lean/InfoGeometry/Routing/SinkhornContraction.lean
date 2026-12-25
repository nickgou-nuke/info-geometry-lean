/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A quantitative rectangular Sinkhorn contraction

Compare two positive right scaling vectors in the same kernel. The maximum
ordered cross-ratio is the exponential of the Hilbert distance (full log
convention, twice the half-log convention in BirkhoffHilbertConeMetric).
Subtracting a fixed multiple of the row-swapped product kernel gives a
nonnegative kernel. Summation then bounds the outgoing ratio by
`(r + c) / (1 + c * r)`, with `c` the least four-entry cross-ratio.
A logarithmic estimate gives a uniform, generally non-sharp contraction.

No fixed point or feasibility hypothesis enters the comparison. Applying
it to a fixed point gives convergence in projective distance. This does
not imply ordinary convergence of unnormalized potentials.
-/

noncomputable section
open Filter
open scoped BigOperators Topology

namespace InfoGeometry.Routing.SinkhornContraction

variable {I J : Type*}

/-- Matrix action before taking the marginal-weighted reciprocal. -/
def mass [Fintype J] (K : I → J → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, K i j * x j

/-- One scaling update, either row or column depending on the kernel. -/
def step [Fintype J] (K : I → J → ℝ) (a : I → ℝ) (x : J → ℝ) (i : I) : ℝ :=
  a i / mass K x i

/-- A full row-then-column update of the right scaling vector. -/
def sweep [Fintype I] [Fintype J] (K : I → J → ℝ) (a : I → ℝ) (b x : J → ℝ) : J → ℝ :=
  step (fun j i => K i j) b (step K a x)

/-- The largest ordered ratio of the coordinate ratios. -/
def radius [Fintype J] [Nonempty J] (x y : J → ℝ) : ℝ :=
  (Finset.univ : Finset (J × J)).sup' Finset.univ_nonempty
    (fun p => x p.1 * y p.2 / (y p.1 * x p.2))

/-- Hilbert projective distance on positive vectors with the full log convention. -/
def hilbertDist [Fintype J] [Nonempty J] (x y : J → ℝ) : ℝ :=
  Real.log (radius x y)

variable [Fintype J] [Nonempty J]
variable {K : I → J → ℝ} {a : I → ℝ} {b x y : J → ℝ}

theorem mass_pos (hK : ∀ i j, 0 < K i j) (hx : ∀ j, 0 < x j) (i : I) :
    0 < mass K x i :=
  Finset.sum_pos (fun j _ => mul_pos (hK i j) (hx j)) Finset.univ_nonempty

theorem step_pos (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hx : ∀ j, 0 < x j) (i : I) : 0 < step K a x i :=
  div_pos (ha i) (mass_pos hK hx i)

private theorem ratio_le_radius (x y : J → ℝ) (j k : J) :
    x j * y k / (y j * x k) ≤ radius x y :=
  Finset.le_sup' (fun p : J × J => x p.1 * y p.2 / (y p.1 * x p.2))
    (Finset.mem_univ (j, k))

theorem one_le_radius (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    1 ≤ radius x y := by
  obtain ⟨j⟩ := ‹Nonempty J›
  have h := ratio_le_radius x y j j
  rw [mul_comm (x j) (y j), div_self (mul_pos (hy j) (hx j)).ne'] at h
  exact h

omit [Nonempty J] in
private theorem product_mass (K : I → J → ℝ) (i l : I) (x y : J → ℝ) :
    mass K x i * mass K y l =
      ∑ j, ∑ k, K i j * K l k * (x j * y k) := by
  unfold mass
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

omit [Nonempty J] in
private theorem sub_product_mass (K : I → J → ℝ) (i l : I) (c : ℝ) (x y : J → ℝ) :
    (∑ j, ∑ k, (K i j * K l k - c * (K l j * K i k)) * (x j * y k)) =
      mass K x i * mass K y l - c * (mass K x l * mass K y i) := by
  rw [product_mass, product_mass]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

variable [Fintype I] [Nonempty I]

/-- A data-dependent lower bound on the ratio of any two opposite products. -/
def crossFloor (K : I → J → ℝ) : ℝ :=
  (Finset.univ : Finset ((I × I) × (J × J))).inf' Finset.univ_nonempty
    (fun p => K p.1.1 p.2.1 * K p.1.2 p.2.2 / (K p.1.2 p.2.1 * K p.1.1 p.2.2))

theorem crossFloor_pos (hK : ∀ i j, 0 < K i j) : 0 < crossFloor K := by
  rw [crossFloor, Finset.lt_inf'_iff]
  exact fun _ _ => div_pos (mul_pos (hK _ _) (hK _ _)) (mul_pos (hK _ _) (hK _ _))

private theorem swap_le (hK : ∀ i j, 0 < K i j) (i l : I) (j k : J) :
    crossFloor K * (K l j * K i k) ≤ K i j * K l k := by
  rw [← le_div_iff₀ (mul_pos (hK l j) (hK i k))]
  exact Finset.inf'_le
    (fun p : (I × I) × (J × J) =>
      K p.1.1 p.2.1 * K p.1.2 p.2.2 / (K p.1.2 p.2.1 * K p.1.1 p.2.2))
    (Finset.mem_univ ((i, l), (j, k)))

private theorem mass_cross_le (hK : ∀ i j, 0 < K i j)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (i l : I) :
    mass K x i * mass K y l * (1 + crossFloor K * radius x y) ≤
      (radius x y + crossFloor K) * (mass K y i * mass K x l) := by
  let w := fun j k => K i j * K l k - crossFloor K * (K l j * K i k)
  have h : (∑ j, ∑ k, w j k * (x j * y k)) ≤
      radius x y * (∑ j, ∑ k, w j k * (y j * x k)) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    rw [mul_left_comm (radius x y)]
    exact mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (mul_pos (hy j) (hx k))).mp (ratio_le_radius x y j k))
      (sub_nonneg.mpr (swap_le hK i l j k))
  unfold w at h
  rw [sub_product_mass, sub_product_mass] at h
  linear_combination h

/-- The rational cross-ratio bound before taking logarithms. -/
theorem radius_step_le (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    radius (step K a x) (step K a y) ≤
      (radius x y + crossFloor K) / (1 + crossFloor K * radius x y) := by
  have hd := add_pos zero_lt_one
    (mul_pos (crossFloor_pos hK) (zero_lt_one.trans_le (one_le_radius hx hy)))
  unfold radius at *
  apply Finset.sup'_le
  rintro ⟨i, l⟩ _
  have heq : step K a x i * step K a y l / (step K a y i * step K a x l) =
      mass K x l * mass K y i / (mass K y l * mass K x i) := by
    unfold step
    field_simp [(ha i).ne', (ha l).ne', (mass_pos hK hx i).ne', (mass_pos hK hx l).ne',
      (mass_pos hK hy i).ne', (mass_pos hK hy l).ne']
  dsimp only
  rw [heq]
  exact (div_le_div_iff₀ (mul_pos (mass_pos hK hy l) (mass_pos hK hx i)) hd).mpr
    (mass_cross_le hK hx hy l i)

/-- Weighted concavity at `1,r` via the two supporting-line bounds for log. -/
private theorem log_ratio_le {c r : ℝ} (hc : 0 < c) (hr : 1 ≤ r) :
    Real.log ((r + c) / (1 + c * r)) ≤ 1 / (1 + c) * Real.log r := by
  have hr0 := zero_lt_one.trans_le hr
  have hd := add_pos zero_lt_one (mul_pos hc hr0)
  have hc1 := add_pos zero_lt_one hc
  let t := (1 + c * r) / (1 + c)
  have ht : 0 < t := div_pos hd hc1
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hr0 ht)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos zero_lt_one ht)
  rw [Real.log_div hr0.ne' ht.ne'] at h₁
  rw [Real.log_div one_ne_zero ht.ne', Real.log_one] at h₂
  have hz : 1 / t - 1 + c * (r / t - 1) = 0 := by
    unfold t
    rw [div_div_eq_mul_div, div_div_eq_mul_div]
    field_simp
    ring
  have hj : c * Real.log r ≤ (1 + c) * Real.log t := by
    have h₃ := mul_le_mul_of_nonneg_left h₁ hc.le
    linear_combination h₂ + h₃ + hz
  have hu : (r + c) / (1 + c * r) ≤ r / t := by
    unfold t
    rw [div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hd.le
    linear_combination mul_le_mul_of_nonneg_right hr hc.le
  refine (Real.log_le_log (div_pos (add_pos hr0 hc) hd) hu).trans ?_
  rw [Real.log_div hr0.ne' ht.ne', one_div_mul_eq_div, le_div_iff₀ hc1]
  linear_combination hj

/-- Uniform contraction coefficient for one update. -/
def halfRate (K : I → J → ℝ) : ℝ := 1 / (1 + crossFloor K)

/-- Uniform coefficient for a full sweep in the right scaling vector. -/
def rate (K : I → J → ℝ) : ℝ := halfRate (fun j i => K i j) * halfRate K

theorem halfRate_pos (hK : ∀ i j, 0 < K i j) : 0 < halfRate K :=
  div_pos zero_lt_one (add_pos zero_lt_one (crossFloor_pos hK))

theorem halfRate_lt_one (hK : ∀ i j, 0 < K i j) : halfRate K < 1 := by
  have hc := crossFloor_pos hK
  rw [halfRate, div_lt_iff₀ (add_pos zero_lt_one hc), one_mul]
  exact lt_add_of_pos_right _ hc

theorem rate_pos (hK : ∀ i j, 0 < K i j) : 0 < rate K :=
  mul_pos (halfRate_pos (fun j i => hK i j)) (halfRate_pos hK)

theorem rate_lt_one (hK : ∀ i j, 0 < K i j) : rate K < 1 := by
  calc
    rate K ≤ 1 * halfRate K :=
      mul_le_mul_of_nonneg_right (halfRate_lt_one (fun j i => hK i j)).le (halfRate_pos hK).le
    _ < 1 := by rw [one_mul]; exact halfRate_lt_one hK

theorem step_contracts (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    hilbertDist (step K a x) (step K a y) ≤ halfRate K * hilbertDist x y := by
  have ho := one_le_radius (step_pos hK ha hx) (step_pos hK ha hy)
  exact (Real.log_le_log (zero_lt_one.trans_le ho) (radius_step_le hK ha hx hy)).trans
    (log_ratio_le (crossFloor_pos hK) (one_le_radius hx hy))

theorem sweep_pos (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (j : J) : 0 < sweep K a b x j :=
  step_pos (fun j i => hK i j) hb (step_pos hK ha hx) j

theorem sweep_contracts (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    hilbertDist (sweep K a b x) (sweep K a b y) ≤ rate K * hilbertDist x y := by
  rw [rate, mul_assoc]
  exact (step_contracts (fun j i => hK i j) hb (step_pos hK ha hx) (step_pos hK ha hy)).trans
    (mul_le_mul_of_nonneg_left (step_contracts hK ha hx hy)
      (halfRate_pos (fun j i => hK i j)).le)

theorem iterate_pos (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (n : ℕ) :
    ∀ j, 0 < (sweep K a b)^[n] x j := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sweep_pos hK ha hb ih

/-- Geometric comparison of two trajectories from arbitrary positive starts. -/
theorem sweep_geometric (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (n : ℕ) :
    hilbertDist ((sweep K a b)^[n] x) ((sweep K a b)^[n] y) ≤
      rate K ^ n * hilbertDist x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (sweep_contracts hK ha hb (iterate_pos hK ha hb hx n)
      (iterate_pos hK ha hb hy n)).trans (mul_le_mul_of_nonneg_left ih (rate_pos hK).le)

/-- In particular the distance to a positive fixed point tends to zero by
taking it as the second initial vector and using `Function.iterate_fixed`. -/
theorem sweep_tendsto (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) :
    Tendsto (fun n => hilbertDist ((sweep K a b)^[n] x) ((sweep K a b)^[n] y))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => rate K ^ n * hilbertDist x y) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (rate_pos hK).le (rate_lt_one hK)).mul_const
        (hilbertDist x y)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · exact fun n => Real.log_nonneg (one_le_radius (iterate_pos hK ha hb hx n)
      (iterate_pos hK ha hb hy n))
  · exact sweep_geometric hK ha hb hx hy

/-- Fix the scalar gauge by measuring a log coordinate relative to another. -/
def relativeLog (x : J → ℝ) (j k : J) : ℝ := Real.log (x j) - Real.log (x k)

omit [Fintype I] [Nonempty I] in
theorem relativeLog_dist_le (hx : ∀ j, 0 < x j) (hy : ∀ j, 0 < y j) (j k : J) :
    dist (relativeLog x j k) (relativeLog y j k) ≤ hilbertDist x y := by
  have h (s t : J) : Real.log (x s) + Real.log (y t) -
      (Real.log (y s) + Real.log (x t)) ≤ hilbertDist x y := by
    rw [← Real.log_mul (hx s).ne' (hy t).ne', ← Real.log_mul (hy s).ne' (hx t).ne',
      ← Real.log_div (mul_pos (hx s) (hy t)).ne' (mul_pos (hy s) (hx t)).ne']
    exact Real.log_le_log (div_pos (mul_pos (hx s) (hy t)) (mul_pos (hy s) (hx t)))
      (ratio_le_radius x y s t)
  rw [Real.dist_eq, abs_le]
  unfold relativeLog
  constructor
  · linear_combination h k j
  · linear_combination h j k

/-- Each gauge-fixed log coordinate has a limit with an explicit tail bound.
The bound uses only the first sweep and the kernel. -/
theorem relativeLog_geometric_limit (hK : ∀ i j, 0 < K i j) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hx : ∀ j, 0 < x j) (j k : J) :
    ∃ L : ℝ, Tendsto (fun n => relativeLog ((sweep K a b)^[n] x) j k) atTop (𝓝 L) ∧
      ∀ n, dist (relativeLog ((sweep K a b)^[n] x) j k) L ≤
        hilbertDist x (sweep K a b x) * rate K ^ n / (1 - rate K) := by
  let f := fun n : ℕ => relativeLog ((sweep K a b)^[n] x) j k
  have hs (n : ℕ) : dist (f n) (f (n + 1)) ≤ hilbertDist x (sweep K a b x) * rate K ^ n := by
    unfold f
    rw [Function.iterate_succ_apply, mul_comm _ (rate K ^ n)]
    have hy := sweep_pos hK ha hb hx
    exact (relativeLog_dist_le (iterate_pos hK ha hb hx n) (iterate_pos hK ha hb hy n) j k).trans
      (sweep_geometric hK ha hb hx hy n)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric _ _ (rate_lt_one hK) hs)
  exact ⟨L, hL, dist_le_of_le_geometric_of_tendsto _ _ (rate_lt_one hK) hs hL⟩

end InfoGeometry.Routing.SinkhornContraction
