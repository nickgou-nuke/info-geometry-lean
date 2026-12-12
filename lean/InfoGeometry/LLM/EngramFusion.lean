/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramAddress
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Basic.Real.Sign

/-!
# Engram fusion for one hyperconnection stream

The input to the key and value projections is the whole tuple of embeddings.
The value projection is shared between streams. Instantiate the key projection,
query and normalization gains separately for each stream. All operations are real.
The convolution weights are indexed by lag, reversing PyTorch kernel order.
-/

noncomputable section
namespace InfoGeometry.LLM.Engram
open CausalNGramMemory

/-- The demo clamps before the square root, then multiplies by the original sign. -/
def gate (s : ℝ) : ℝ :=
  Real.sigmoid (Real.sqrt (max |s| (1 / 1000000)) * Real.sign s)

theorem gate_bounds (s : ℝ) : 0 < gate s ∧ gate s < 1 :=
  ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩

theorem gate_zero : gate 0 = 2⁻¹ := by
  rw [gate, Real.sign_zero, mul_zero, Real.sigmoid_zero]

theorem gate_neg (s : ℝ) : gate (-s) = 1 - gate s := by
  rw [gate, Real.sign_neg, abs_neg, mul_neg, Real.sigmoid_neg, gate]

theorem gate_small_pos {s : ℝ} (h : 0 < s) (hs : s ≤ 1 / 1000000) :
    gate s = Real.sigmoid (Real.sqrt (1 / 1000000)) := by
  rw [gate, abs_of_pos h, max_eq_right hs, Real.sign_of_pos h, mul_one]

/-- The positive plateau has a genuine gap from the value at zero.
In particular, a cache error estimate cannot assume a global Lipschitz gate. -/
theorem gate_discontinuous : ¬ ContinuousAt gate 0 := by
  intro hc
  let c := Real.sigmoid (Real.sqrt (1 / 1000000))
  have h : gate 0 < c := by
    rw [gate_zero, ← Real.sigmoid_zero]
    exact Real.sigmoid_lt (Real.sqrt_pos.2 (by norm_num))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hc _ (dist_pos.mpr h.ne')
  let s := min (δ / 2) (1 / 1000000)
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hsmall : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have he : gate s = c := gate_small_pos hs (min_le_right _ _)
  have hh := hclose hsmall
  rw [he] at hh
  exact (lt_irrefl _ hh)

variable {D E T : Type*} [Fintype D]

/-- Per-coordinate gain, with the epsilon inside the root. -/
def rms (ε : ℝ) (gain x : D → ℝ) (i : D) : ℝ :=
  gain i * x i / Real.sqrt ((∑ j, x j ^ 2) / Fintype.card D + ε)

/-- The two key/query normalizations and the short-convolution normalization
can have different gains. The embedding coordinate and the two projections
are parameters. The results below apply to arbitrary deterministic projections. -/
structure Stream (D E : Type*) where
  projectKey : (Head → E) → D → ℝ
  projectValue : (Head → E) → D → ℝ
  keyGain : D → ℝ
  queryGain : D → ℝ
  convGain : D → ℝ
  eps : ℝ
  weight : Fin 4 → D → ℝ

namespace Stream

/-- One channel, one active tap at lag nine and the first trigram embedding.
The zero key keeps the gate at one half. -/
def lagProbe : Stream Unit ℝ where
  projectKey := 0
  projectValue := fun e _ => e (true, 0)
  keyGain := 1
  queryGain := 1
  convGain := 1
  eps := 1 / 100000
  weight := fun k _ => if k = 3 then 1 else 0

/-- Real affine projections on the concatenated head embeddings.
The outer index of the weights is an output coordinate. -/
def affine {F : Type*} [Fintype F] (wk wv : D → Head → F → ℝ)
    (bk bv gk gq gc : D → ℝ) (ε : ℝ) (w : Fin 4 → D → ℝ) : Stream D (F → ℝ) where
  projectKey e i := bk i + ∑ h, ∑ j, wk i h j * e h j
  projectValue e i := bv i + ∑ h, ∑ j, wv i h j * e h j
  keyGain := gk
  queryGain := gq
  convGain := gc
  eps := ε
  weight := w

variable (s : Stream D E)

def score (e : Head → E) (x : D → ℝ) : ℝ :=
  (∑ j, rms s.eps s.keyGain (s.projectKey e) j * rms s.eps s.queryGain x j) /
    Real.sqrt (Fintype.card D)

def value (e : Head → E) (x : D → ℝ) (i : D) : ℝ :=
  gate (s.score e x) * s.projectValue e i

/-- A finite gate can attenuate a nonzero coordinate but cannot turn it off. -/
theorem value_zero_iff (e : Head → E) (x : D → ℝ) (i : D) :
    s.value e x i = 0 ↔ s.projectValue e i = 0 := by
  rw [value, mul_eq_zero, or_iff_right (gate_bounds _).1.ne']

/-- The address at time t includes the token at t. -/
def atTime (m : Mixer T) (p : Bool → Fin 8 → ℕ) (xs : List T) (t : ℕ) :=
  address width (key m p) (xs.take (t + 1))

variable (m : Mixer T) (p : Bool → Fin 8 → ℕ)

def point (table : Head × ℕ → E) (xs : List T) (x : ℕ → D → ℝ) (t : ℕ) : D → ℝ :=
  s.value (table ∘ atTime m p xs t) (x t)

/-- Depthwise cross-correlation in lag order. Missing inputs contribute zero
after normalization. Truncated subtraction never aliases a missing tap to time zero. -/
def conv (v : ℕ → D → ℝ) (t : ℕ) (i : D) : ℝ :=
  ∑ k : Fin 4, if 3 * k.val ≤ t then
    s.weight k i * rms (1 / 100000) s.convGain (v (t - 3 * k.val)) i else 0

/-- Include the backbone residual, the gated value and the SiLU of the convolution. -/
def output (table : Head × ℕ → E) (xs : List T) (x : ℕ → D → ℝ) (t : ℕ) (i : D) : ℝ :=
  let v := s.point m p table xs x
  let z := s.conv v t i
  x t i + (v t i + z * Real.sigmoid z)

/-- The first three outputs have only one valid tap. -/
theorem conv_start (v : ℕ → D → ℝ) (i : D) {t : ℕ} (ht : t < 3) :
    s.conv v t i = s.weight 0 i * rms (1 / 100000) s.convGain (v t) i := by
  unfold conv
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp
  · intro k _ hk
    have hpos : 0 < k.val := Fin.pos_of_ne_zero hk
    exact ite_eq_right (Nat.not_le_of_lt (ht.trans_le (by omega)))
  · simp

/-- Only the four valid taps matter. The agreeing inputs can come from different
token histories, hidden-state sequences and backing tables. -/
theorem output_eq (table cache : Head × ℕ → E) (xs ys : List T) (x y : ℕ → D → ℝ)
    (t : ℕ) (h : ∀ k : Fin 4, 3 * k.val ≤ t →
      let u := t - 3 * k.val
      x u = y u ∧ table ∘ atTime m p xs u = cache ∘ atTime m p ys u) :
    s.output m p table xs x t = s.output m p cache ys y t := by
  have hp (k : Fin 4) (hk : 3 * k.val ≤ t) :
      s.point m p table xs x (t - 3 * k.val) = s.point m p cache ys y (t - 3 * k.val) := by
    rw [point, point, (h k hk).1, (h k hk).2]
  have hc : s.conv (s.point m p table xs x) t = s.conv (s.point m p cache ys y) t := by
    funext i
    unfold conv
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : 3 * k.val ≤ t
    · rw [ite_eq_left hk, ite_eq_left hk, hp k hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
  have hx : x t = y t := by simpa using (h 0 (by simp)).1
  have hv : s.point m p table xs x t = s.point m p cache ys y t := by
    simpa using hp 0 (by simp)
  funext i
  simp only [output, hx, hv, hc]

/-- Changes in the future are harmless, as are changes to cache rows outside
the footprints of the valid taps. Hidden states are fixed at the cut and before it. -/
theorem prefetch (table cache : Head × ℕ → E) (seen future : List T) (x y : ℕ → D → ℝ)
    (t : ℕ) (ht : t < seen.length) (hx : ∀ u ≤ t, x u = y u)
    (hc : ∀ k : Fin 4, 3 * k.val ≤ t →
      ∀ r ∈ footprint (atTime m p seen (t - 3 * k.val)), table r = cache r) :
    s.output m p table (seen ++ future) x t = s.output m p cache seen y t := by
  apply s.output_eq
  intro k hk
  refine ⟨hx _ (Nat.sub_le _ _), ?_⟩
  funext i
  simp only [Function.comp_apply, atTime, List.take_append_of_le_length
    (Nat.succ_le_of_lt ((Nat.sub_le t (3 * k.val)).trans_lt ht))]
  exact hc k hk _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

/-- The exact static fibers also suffice after dynamic gating and refinement,
provided that the queries match at every valid tap. Table injectivity is unnecessary. -/
theorem output_of_signatures (hp : ∀ b, Covers (p b)) (hm : m.Fits) (ho : 0 < m.old)
    (table : Head × ℕ → E) (xs ys : List T) (x y : ℕ → D → ℝ) (t : ℕ)
    (h : ∀ k : Fin 4, 3 * k.val ≤ t →
      let u := t - 3 * k.val
      x u = y u ∧ signatureOf m (xs.take (u + 1)) = signatureOf m (ys.take (u + 1))) :
    s.output m p table xs x t = s.output m p table ys y t := by
  apply s.output_eq
  intro k hk
  exact ⟨(h k hk).1, congrArg (table ∘ ·) ((address_eq_iff m p hp hm ho _ _).mpr (h k hk).2)⟩

/-- At a common time index the direct token window has length at most twelve.
The four hidden states are separate inputs and can carry earlier information. -/
theorem twelve_tokens (table : Head × ℕ → E) (a b tail : List T) (x y : ℕ → D → ℝ)
    (hab : a.length = b.length) (hl : 12 ≤ tail.length)
    (hx : ∀ k : Fin 4,
      x (a.length + tail.length - 1 - 3 * k.val) = y (a.length + tail.length - 1 - 3 * k.val)) :
    s.output m p table (a ++ tail) x (a.length + tail.length - 1) =
      s.output m p table (b ++ tail) y (a.length + tail.length - 1) := by
  apply s.output_eq
  intro k _
  refine ⟨hx k, ?_⟩
  have hk := k.isLt
  have hw : ∀ h, width h ≤ (tail.take (tail.length - 3 * k.val)).length := by
    intro h
    rw [List.length_take]
    have hlen : 3 ≤ tail.length - 3 * k.val := by
      exact le_trans (by omega : 3 ≤ 12 - 3 * k.val) (Nat.sub_le_sub_right hl _)
    have hi : width h ≤ 3 := by unfold width; split <;> decide
    exact le_min (hi.trans hlen) ((hi.trans hlen).trans (Nat.sub_le _ _))
  have align (c : List T) (hc : c.length = a.length) :
      atTime m p (c ++ tail) (a.length + tail.length - 1 - 3 * k.val) =
        address width (key m p) (tail.take (tail.length - 3 * k.val)) := by
    rw [atTime, show a.length + tail.length - 1 - 3 * k.val + 1 =
        c.length + (tail.length - 3 * k.val) by omega, List.take_length_add_append]
    exact address_of_suffix _ _ _ _ hw
  rw [align a rfl, align b hab.symm]

end Stream
end InfoGeometry.LLM.Engram
