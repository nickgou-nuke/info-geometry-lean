/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.GolayLeechDecoder

/-!
# The open unit ball decoder for the Leech numerator

We close the two remaining branches of the minimum norm argument and use
subtraction in the numerator subgroup. A real observation can decode to
at most one lattice point at squared distance strictly below one. The
decoder specifies exact real arithmetic and makes no running-time claim.
-/

namespace InfoGeometry.Canonical.LeechBall

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay LeechLattice LeechEvenIntegral GolayToLeech
open GolayConstructionA (IntegerWord24)

/-- A nonzero integral vector of even coordinate sum has squared norm at least two. -/
theorem even_sum_lower {z : IntegerWord24} (hz : Even (coordinateSum z)) (hne : z ≠ 0) :
    2 ≤ normSqNumerator z := by
  have hdiv : 2 ∣ normSqNumerator z - coordinateSum z := by
    rw [normSqNumerator, coordinateSum, ← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rcases Int.even_or_odd' (z i) with ⟨k, h | h⟩
    · rw [h]
      exact ⟨2 * k * k - k, by ring⟩
    · rw [h]
      exact ⟨2 * k * k + k, by ring⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hne (funext h)
  have hpos : 0 < normSqNumerator z := by
    unfold normSqNumerator
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg (z j))
      ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  obtain ⟨k, hk⟩ := hz
  omega

/-- The odd branch has squared numerator at least 24 and divisible by 16.
For the even branch, use the Golay bound or the parity of the residual sum. -/
theorem numerator_lower {a : IntegerWord24} (ha : a ∈ numerator) (hne : a ≠ 0) :
    32 ≤ normSqNumerator a := by
  rcases ha with ⟨c, hc, z, hz, rfl⟩ | ⟨c, hc, z, hz, rfl⟩
  · by_cases h : c = 0
    · subst c
      have hz0 : z ≠ 0 := by
        intro he
        apply hne
        funext i
        simp [evenNumerator, he]
      have hnorm : normSqNumerator (evenNumerator 0 z) = 16 * normSqNumerator z := by
        rw [normSq_even]
        simp [normSqNumerator, hammingWeight]
      rw [hnorm]
      have := even_sum_lower hz hz0
      omega
    · exact evenNumerator_normSq_ge_32_of_codeword_ne_zero hc h z
  · have h := GolayLeechDecoder.odd_lower c 0 z
    have hzero : golayNumeratorLift 0 = 0 := by
      funext i
      simp [golayNumeratorLift, evenNumerator]
    rw [GolayLeechDecoder.score, hzero, sub_zero] at h
    have hd := leech_sixteen_dvd_normSq (oddNumerator_mem hc hz)
    omega

/-- Squared Euclidean distance in the normalization with scale 1 / √8. -/
noncomputable def errorSq (a : IntegerWord24) (r : Fin 24 → ℝ) : ℝ :=
  ∑ i, (scaledRealization a i - r i) ^ 2

theorem errorSq_scaled (a b : IntegerWord24) :
    errorSq a (scaledRealization b) = (normSqNumerator (a - b) : ℝ) / 8 := by
  rw [← scaledRealization_normSq]
  unfold errorSq
  apply Finset.sum_congr rfl
  intro i _
  simp [scaledRealization, sub_div, sq]

/-- Distinct lattice points are separated by squared distance at least four. -/
theorem separation {a b : IntegerWord24} (ha : a ∈ numerator) (hb : b ∈ numerator)
    (hne : a ≠ b) : 4 ≤ errorSq a (scaledRealization b) := by
  have hl := numerator_lower (numeratorAddSubgroup.sub_mem ha hb) (sub_ne_zero.mpr hne)
  have hr : (32 : ℝ) ≤ (normSqNumerator (a - b) : ℝ) := by exact_mod_cast hl
  rw [errorSq_scaled]
  linarith

/-- A common observation costs at least two in total squared distance. -/
theorem two_point_bound {a b : IntegerWord24} (ha : a ∈ numerator) (hb : b ∈ numerator)
    (hne : a ≠ b) (r : Fin 24 → ℝ) : 2 ≤ errorSq a r + errorSq b r := by
  have h : errorSq a (scaledRealization b) ≤ 2 * (errorSq a r + errorSq b r) := by
    unfold errorSq
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    nlinarith [sq_nonneg (scaledRealization a i + scaledRealization b i - 2 * r i)]
  linarith [separation ha hb hne]

theorem unique_nearest {a : IntegerWord24} {r : Fin 24 → ℝ}
    (ha : a ∈ numerator) (hr : errorSq a r < 1) :
    ∀ b ∈ numerator, b ≠ a → errorSq a r < errorSq b r := by
  intro b hb hne
  linarith only [hr, two_point_bound ha hb hne.symm r]

/-- Exact real specification of the strict bounded-distance decoder. -/
noncomputable def decode (r : Fin 24 → ℝ) : Option IntegerWord24 := by
  classical
  exact if h : ∃ a ∈ numerator, errorSq a r < 1 then some h.choose else none

theorem decode_eq_some_iff (r : Fin 24 → ℝ) (a : IntegerWord24) :
    decode r = some a ↔ a ∈ numerator ∧ errorSq a r < 1 := by
  classical
  unfold decode
  split
  · rename_i h
    obtain ⟨hb, he⟩ := h.choose_spec
    rw [Option.some.injEq]
    constructor
    · intro eq
      exact eq ▸ And.intro hb he
    · rintro ⟨ha, hr⟩
      by_contra hne
      linarith [two_point_bound hb ha hne r]
  · rename_i h
    exact iff_of_false (by simp) (fun ha => h ⟨a, ha⟩)

/-- For a hard binary observation, the strict ball recovers the exact
canonical point through one flip. The three-flip result concerns its class. -/
theorem decode_lift_iff (m : Message) (r : Word24) :
    decode (scaledRealization (golayNumeratorLift r)) =
      some (golayNumeratorLift (encode m)) ↔ hammingDist (encode m) r ≤ 1 := by
  have hm : encode m ∈ codeSubmodule := ⟨m, rfl⟩
  rw [decode_eq_some_iff, and_iff_right (golayNumeratorLift_mem _ hm), errorSq_scaled,
    ← scaledRealization_normSq, GolayLeechDecoder.scaled_distance,
    div_lt_iff₀ (by norm_num : (0 : ℝ) < 2), one_mul]
  have h : (hammingDist (encode m) r : ℝ) < 2 ↔ hammingDist (encode m) r < 2 := by
    norm_cast
  rw [h]
  omega

/-- The midpoint has numerator (2,2,0,…,0). The origin and the numerator
(4,4,0,…,0) are both closest points, each at squared distance one. -/
theorem sharp_midpoint :
    let a := evenNumerator 0 twoCoordinateParameter
    let r := scaledRealization (fun i => 2 * twoCoordinateParameter i)
    a ∈ numerator ∧ a ≠ 0 ∧ errorSq a r = 1 ∧ errorSq 0 r = 1 ∧
      (∀ b ∈ numerator, 1 ≤ errorSq b r) ∧ decode r = none := by
  let a := evenNumerator 0 twoCoordinateParameter
  let v : IntegerWord24 := fun i => 2 * twoCoordinateParameter i
  let r := scaledRealization v
  have ha : a ∈ numerator := evenNumerator_mem codeSubmodule.zero_mem (by
    refine ⟨1, ?_⟩
    decide)
  have hne : a ≠ 0 := by
    intro h
    have h0 : a 0 = 0 := congrFun h 0
    exact (by decide : a 0 ≠ 0) h0
  have ha1 : errorSq a r = 1 := by
    rw [show r = scaledRealization v from rfl, errorSq_scaled,
      show normSqNumerator (a - v) = 8 by decide]
    norm_num
  have h01 : errorSq 0 r = 1 := by
    rw [show r = scaledRealization v from rfl, errorSq_scaled,
      show normSqNumerator (0 - v) = 8 by decide]
    norm_num
  have hmin : ∀ b ∈ numerator, 1 ≤ errorSq b r := by
    intro b hb
    by_cases h : b = 0
    · rw [h, h01]
    · linarith [two_point_bound hb zero_mem_numerator h r]
  refine ⟨ha, hne, ha1, h01, hmin, ?_⟩
  change decode r = none
  cases h : decode r with
  | none => rfl
  | some b =>
    obtain ⟨hb, he⟩ := (decode_eq_some_iff r b).mp h
    exact False.elim ((hmin b hb).not_gt he)

theorem no_closed_radius_one :
    ¬ ∃ f : (Fin 24 → ℝ) → Option IntegerWord24,
      ∀ a ∈ numerator, ∀ r, errorSq a r ≤ 1 → f r = some a := by
  rintro ⟨f, hf⟩
  obtain ⟨ha, hne, ha1, h01, _⟩ := sharp_midpoint
  exact hne (Option.some.inj ((hf _ ha _ ha1.le).symm.trans (hf _ zero_mem_numerator _ h01.le)))

end InfoGeometry.Canonical.LeechBall
