/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayOctads
import InfoGeometry.Combinatorics.LeechEvenIntegral
import InfoGeometry.Canonical.GolayToLeech
import InfoGeometry.Canonical.Candidates.LeechFirstShellCount
import Mathlib.Tactic

/-!
# Leech Lattice Open-Unit-Ball Decoder, Sharp Midpoint Boundary, and Shell Readouts

Formalizes continuous nearest-lattice-point decoding in the `1 / √8`-scaled Leech
numerator carrier `LeechLattice.numerator`:
- `distSq` and `errorSq`: squared Euclidean distance in `Fin 24 → ℝ`.
- `min_distSq_ge_four`: distinct points of `numerator` have scaled squared distance `≥ 4`.
- `decodeLeech`, `decodeLeech_eq_some_iff`, `decodeLeech_add_perturbation`: exact open unit
  ball recovery whenever `errorSq v r < 1`.
- Sharp boundary at `errorSq = 1` via `boundaryPoint = (2, 2, 0, …, 0) / √8` and
  `boundaryLatticePoint = (4, 4, 0, …, 0)`: `no_universal_closed_unit_ball_decoder`.
- `leechContacts_ncard = 196560` from `LeechFirstShellCount.constructionB_normFourShell_ncard`.
- Hard-vs-continuous bridge for canonical lifts `golayNumeratorLift c`:
  `errorSq (golayNumeratorLift c) (scaledRealization (golayNumeratorLift w)) = hammingDist c w / 2`.
- Signed Type II octads `signedOctad O N`, `signed_shell_iff`, and `evenSubsets_card_eq_128`.
- Odd-shell Type III readout `residueProj` with 3-error message recovery and
  `no_single_error_position_decoder`.
-/

namespace InfoGeometry.Combinatorics.LeechBall

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.GolayToLeech
open InfoGeometry.Canonical.Candidates.LeechFirstShellCount
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Combinatorics.GolayOctads
open scoped BigOperators

set_option autoImplicit false

private theorem f2_zero_or_one (b : F₂) : b = 0 ∨ b = 1 := by
  have hb : b.val < 2 := b.val_lt
  have hval : b.val = 0 ∨ b.val = 1 := by omega
  rcases hval with h | h
  · exact Or.inl ((ZMod.val_injective 2) (by simpa using h))
  · have h' : b.val = (1 : F₂).val := by change b.val = 1; exact h
    exact Or.inr ((ZMod.val_injective 2) h')

/-- Squared Euclidean distance on `Fin 24 → ℝ`. -/
noncomputable def distSq (x y : Fin 24 → ℝ) : ℝ :=
  ∑ i : Fin 24, (x i - y i) * (x i - y i)

/-- Squared Euclidean error from a lattice numerator vector `v` to a real vector `r`. -/
noncomputable def errorSq (v : IntegerWord24) (r : Fin 24 → ℝ) : ℝ :=
  distSq (scaledRealization v) r

theorem distSq_nonneg (x y : Fin 24 → ℝ) : 0 ≤ distSq x y := by
  unfold distSq
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i - y i)

theorem errorSq_nonneg (v : IntegerWord24) (r : Fin 24 → ℝ) : 0 ≤ errorSq v r :=
  distSq_nonneg (scaledRealization v) r

theorem distSq_comm (x y : Fin 24 → ℝ) : distSq x y = distSq y x := by
  unfold distSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem distSq_self (x : Fin 24 → ℝ) : distSq x x = 0 := by
  simp [distSq]

theorem distSq_triangle_sq (x y z : Fin 24 → ℝ) :
    distSq x z ≤ 2 * distSq x y + 2 * distSq y z := by
  unfold distSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hsq : 0 ≤ ((x i - y i) - (y i - z i)) * ((x i - y i) - (y i - z i)) := mul_self_nonneg _
  nlinarith

theorem scaledRealization_sub (a b : IntegerWord24) :
    scaledRealization (a - b) = fun i => scaledRealization a i - scaledRealization b i := by
  ext i
  simp [scaledRealization, sub_div]

theorem distSq_scaledRealization (a b : IntegerWord24) :
    distSq (scaledRealization a) (scaledRealization b) =
      (LeechLattice.normSqNumerator (a - b) : ℝ) / 8 := by
  rw [← scaledRealization_normSq (a - b), scaledRealization_sub]
  unfold distSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Minimum squared Euclidean distance between distinct scaled Leech points is at least 4. -/
theorem min_distSq_ge_four {a b : IntegerWord24}
    (ha : a ∈ numerator) (hb : b ∈ numerator) (hab : a ≠ b) :
    (4 : ℝ) ≤ distSq (scaledRealization a) (scaledRealization b) := by
  have hsub_mem : a - b ∈ numerator := numeratorAddSubgroup.sub_mem ha hb
  have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h32 : 32 ≤ LeechLattice.normSqNumerator (a - b) :=
    numerator_normSq_ge_32_of_ne_zero hsub_mem hsub_ne
  rw [distSq_scaledRealization]
  have h32r : (32 : ℝ) ≤ (LeechLattice.normSqNumerator (a - b) : ℝ) := by exact_mod_cast h32
  linarith

theorem eq_of_errorSq_lt_one {a b : IntegerWord24} {r : Fin 24 → ℝ}
    (ha : a ∈ numerator) (hb : b ∈ numerator)
    (hra : errorSq a r < 1) (hrb : errorSq b r < 1) : a = b := by
  by_contra hab
  have h4 : (4 : ℝ) ≤ distSq (scaledRealization a) (scaledRealization b) :=
    min_distSq_ge_four ha hb hab
  have htri : distSq (scaledRealization a) (scaledRealization b) ≤
      2 * errorSq a r + 2 * errorSq b r := by
    simpa [errorSq, distSq_comm (scaledRealization b) r] using
      distSq_triangle_sq (scaledRealization a) r (scaledRealization b)
  linarith

open Classical in
/-- Open-unit-ball Leech lattice decoder: returns the unique `v ∈ numerator` with `errorSq v r < 1`. -/
noncomputable def decodeLeech (r : Fin 24 → ℝ) : Option IntegerWord24 :=
  if h : ∃ v ∈ numerator, errorSq v r < 1 then
    some (Classical.choose h)
  else
    none

theorem decodeLeech_eq_some_iff (r : Fin 24 → ℝ) (v : IntegerWord24) :
    decodeLeech r = some v ↔ v ∈ numerator ∧ errorSq v r < 1 := by
  classical
  unfold decodeLeech
  split_ifs with h
  · constructor
    · intro heq
      have hv : Classical.choose h = v := Option.some.inj heq
      rw [← hv]
      exact Classical.choose_spec h
    · rintro ⟨hv_mem, hv_err⟩
      have hspec := Classical.choose_spec h
      have heq := eq_of_errorSq_lt_one hspec.1 hv_mem hspec.2 hv_err
      exact congrArg some heq
  · constructor
    · intro heq; cases heq
    · rintro ⟨hv_mem, hv_err⟩
      exact (h ⟨v, hv_mem, hv_err⟩).elim

theorem decodeLeech_none_iff (r : Fin 24 → ℝ) :
    decodeLeech r = none ↔ ∀ v ∈ numerator, 1 ≤ errorSq v r := by
  classical
  unfold decodeLeech
  split_ifs with h
  · constructor
    · intro hnone; cases hnone
    · intro hge
      rcases h with ⟨v, hv, herr⟩
      linarith [hge v hv]
  · constructor
    · intro _ v hv
      by_contra hlt
      exact h ⟨v, hv, by linarith⟩
    · intro _; rfl

theorem errorSq_add_perturbation (v : IntegerWord24) (η : Fin 24 → ℝ) :
    errorSq v (fun i => scaledRealization v i + η i) = ∑ i : Fin 24, η i * η i := by
  unfold errorSq distSq
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem decodeLeech_add_perturbation {v : IntegerWord24} (hv : v ∈ numerator)
    {η : Fin 24 → ℝ} (hη : (∑ i : Fin 24, η i * η i) < 1) :
    decodeLeech (fun i => scaledRealization v i + η i) = some v := by
  rw [decodeLeech_eq_some_iff]
  refine ⟨hv, ?_⟩
  rw [errorSq_add_perturbation]
  exact hη

/-! ### Sharp boundary at squared distance 1 -/

/-- The integer lattice numerator vector `(4, 4, 0, …, 0)`. -/
def boundaryLatticePoint : IntegerWord24 :=
  evenNumerator (0 : Word24) twoCoordinateParameter

/-- The midpoint `(2, 2, 0, …, 0) / √8` at squared distance 1 from both `0` and `(4, 4, 0, …, 0) / √8`. -/
noncomputable def boundaryPoint : Fin 24 → ℝ :=
  fun i => if i.val < 2 then 2 / Real.sqrt 8 else 0

theorem boundaryLatticePoint_mem : boundaryLatticePoint ∈ numerator := by
  have hz : Even (coordinateSum twoCoordinateParameter) := ⟨1, by decide⟩
  exact evenNumerator_mem codeSubmodule.zero_mem hz

theorem boundaryLatticePoint_ne_zero : boundaryLatticePoint ≠ 0 := by
  intro h0
  have hval := congrFun h0 ⟨0, by decide⟩
  simp [boundaryLatticePoint, evenNumerator, twoCoordinateParameter, wordLift, bitLift] at hval

theorem errorSq_zero_boundaryPoint : errorSq 0 boundaryPoint = 1 := by
  unfold errorSq distSq
  have hterm : ∀ i : Fin 24,
      (scaledRealization 0 i - boundaryPoint i) * (scaledRealization 0 i - boundaryPoint i) =
        if i.val < 2 then (1 / 2 : ℝ) else 0 := by
    intro i
    by_cases hi : i.val < 2
    · have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
      simp only [scaledRealization, Pi.zero_apply, Int.cast_zero, zero_div, boundaryPoint, hi,
        ↓reduceIte, zero_sub, neg_mul_neg]
      rw [div_mul_div_comm, hsq]
      norm_num
    · simp [scaledRealization, boundaryPoint, hi]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsum : (∑ i : Fin 24, if i.val < 2 then (1 / 2 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin 24 => i.val < 2).card : ℝ) * (1 / 2 : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin 24 => i.val < 2).card = 2 := by decide
  rw [hsum, hcard]
  norm_num

theorem errorSq_boundaryLatticePoint_boundaryPoint :
    errorSq boundaryLatticePoint boundaryPoint = 1 := by
  unfold errorSq distSq
  have hterm : ∀ i : Fin 24,
      (scaledRealization boundaryLatticePoint i - boundaryPoint i) *
        (scaledRealization boundaryLatticePoint i - boundaryPoint i) =
          if i.val < 2 then (1 / 2 : ℝ) else 0 := by
    intro i
    by_cases hi : i.val < 2
    · have hsq : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
      have hb : boundaryLatticePoint i = 4 := by
        simp [boundaryLatticePoint, evenNumerator, twoCoordinateParameter, wordLift, bitLift, hi]
      simp only [scaledRealization, hb, Int.cast_ofNat, boundaryPoint, hi, ↓reduceIte]
      have hsub : (4 : ℝ) / Real.sqrt 8 - 2 / Real.sqrt 8 = 2 / Real.sqrt 8 := by ring
      rw [hsub, div_mul_div_comm, hsq]
      norm_num
    · have hb : boundaryLatticePoint i = 0 := by
        simp [boundaryLatticePoint, evenNumerator, twoCoordinateParameter, wordLift, bitLift, hi]
      simp [scaledRealization, hb, boundaryPoint, hi]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hsum : (∑ i : Fin 24, if i.val < 2 then (1 / 2 : ℝ) else 0) =
      ((Finset.univ.filter fun i : Fin 24 => i.val < 2).card : ℝ) * (1 / 2 : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter fun i : Fin 24 => i.val < 2).card = 2 := by decide
  rw [hsum, hcard]
  norm_num

theorem closedBall_tangent_inter_midpoint :
    (0 : IntegerWord24) ∈ numerator ∧ boundaryLatticePoint ∈ numerator ∧
      (0 : IntegerWord24) ≠ boundaryLatticePoint ∧
      errorSq 0 boundaryPoint ≤ 1 ∧ errorSq boundaryLatticePoint boundaryPoint ≤ 1 :=
  ⟨zero_mem_numerator, boundaryLatticePoint_mem, boundaryLatticePoint_ne_zero.symm,
    le_of_eq errorSq_zero_boundaryPoint, le_of_eq errorSq_boundaryLatticePoint_boundaryPoint⟩

theorem no_universal_closed_unit_ball_decoder :
    ¬ ∃ dec : (Fin 24 → ℝ) → Option IntegerWord24,
      ∀ v ∈ numerator, ∀ r : Fin 24 → ℝ, errorSq v r ≤ 1 → dec r = some v := by
  rintro ⟨dec, hdec⟩
  have h0 := hdec 0 zero_mem_numerator boundaryPoint (le_of_eq errorSq_zero_boundaryPoint)
  have h1 := hdec boundaryLatticePoint boundaryLatticePoint_mem boundaryPoint
    (le_of_eq errorSq_boundaryLatticePoint_boundaryPoint)
  rw [h0] at h1
  exact boundaryLatticePoint_ne_zero (Option.some.inj h1).symm

/-- Number of minimal norm-4 contacts in the scaled Leech lattice equals `196,560`. -/
theorem leechContacts_ncard : constructionBNormFourShell.ncard = 196560 :=
  constructionB_normFourShell_ncard

/-! ### Hard vs. continuous binary lift bridge -/

theorem golayNumeratorLift_mem_iff (w : Word24) :
    golayNumeratorLift w ∈ numerator ↔ w ∈ codeSubmodule := by
  constructor
  · rintro (⟨c, hc, z, _, heq⟩ | ⟨c, _, z, _, heq⟩)
    · have hweq : w = c := by
        ext i
        have hi := congrFun heq i
        simp only [golayNumeratorLift, evenNumerator, wordLift, Pi.zero_apply, mul_zero,
          add_zero] at hi
        have hbit : bitLift (w i) = bitLift (c i) + 2 * z i := by omega
        have hc2 := congrArg (fun k : ℤ => (k : F₂)) hbit
        have h20 : ((2 : ℤ) : F₂) = 0 := by decide
        simp only [Int.cast_add, Int.cast_mul, bitLift_cast, h20, zero_mul, add_zero] at hc2
        exact hc2
      rwa [hweq]
    · exfalso
      have hi := congrFun heq ⟨0, by decide⟩
      simp only [golayNumeratorLift, evenNumerator, oddNumerator, wordLift] at hi
      omega
  · intro hw
    exact golayNumeratorLift_mem w hw

theorem errorSq_golayNumeratorLift (c w : Word24) :
    errorSq (golayNumeratorLift c) (scaledRealization (golayNumeratorLift w)) =
      (hammingDist c w : ℝ) / 2 := by
  rw [errorSq, distSq_scaledRealization]
  have hnum : LeechLattice.normSqNumerator (golayNumeratorLift c - golayNumeratorLift w) =
      4 * (hammingDist c w : ℤ) := by
    have hwt : (hammingDist c w : ℤ) = ∑ i : Fin 24, if (c + w) i = 0 then 0 else 1 :=
      hammingWeight_eq_sum (c + w)
    rw [hwt, Finset.mul_sum]
    unfold LeechLattice.normSqNumerator
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply, golayNumeratorLift, evenNumerator, wordLift, Pi.zero_apply,
      mul_zero, add_zero, Pi.add_apply]
    rcases f2_zero_or_one (c i) with hc | hc <;>
      rcases f2_zero_or_one (w i) with hw | hw <;>
      simp [hc, hw, bitLift, F₂_add_self]
  rw [hnum]
  push_cast
  ring

theorem errorSq_golayNumeratorLift_lt_one_iff (c w : Word24) :
    errorSq (golayNumeratorLift c) (scaledRealization (golayNumeratorLift w)) < 1 ↔
      hammingDist c w ≤ 1 := by
  rw [errorSq_golayNumeratorLift]
  constructor
  · intro h
    have hlt : (hammingDist c w : ℝ) < 2 := by linarith
    have hnat : hammingDist c w < 2 := by exact_mod_cast hlt
    omega
  · intro h
    have hr : (hammingDist c w : ℝ) ≤ 1 := by exact_mod_cast h
    linarith

theorem errorSq_golayNumeratorLift_le_three_halves_iff (c w : Word24) :
    errorSq (golayNumeratorLift c) (scaledRealization (golayNumeratorLift w)) ≤ (3 / 2 : ℝ) ↔
      hammingDist c w ≤ 3 := by
  rw [errorSq_golayNumeratorLift]
  constructor
  · intro h
    have hle : (hammingDist c w : ℝ) ≤ 3 := by linarith
    exact_mod_cast hle
  · intro h
    have hr : (hammingDist c w : ℝ) ≤ 3 := by exact_mod_cast h
    linarith

theorem decodeLeech_golayNumeratorLift_iff (c w : Word24) :
    decodeLeech (scaledRealization (golayNumeratorLift w)) = some (golayNumeratorLift c) ↔
      c ∈ codeSubmodule ∧ hammingDist c w ≤ 1 := by
  rw [decodeLeech_eq_some_iff, golayNumeratorLift_mem_iff, errorSq_golayNumeratorLift_lt_one_iff]

/-! ### Signed Type II octads and 128 sign patterns -/

/-- Integral Type II vector `2 * 1_O - 4 * 1_N` supported on `O` with negative signs on `N`. -/
def signedOctad (O N : Finset (Fin 24)) : IntegerWord24 :=
  fun i => 2 * (if i ∈ O then 1 else 0) - 4 * (if i ∈ N then 1 else 0)

theorem signedOctad_eq_evenNumerator (O N : Finset (Fin 24)) :
    signedOctad O N = evenNumerator (indicator O) (fun i => if i ∈ N then -1 else 0) := by
  ext i
  by_cases hiO : i ∈ O <;> by_cases hiN : i ∈ N <;>
    simp [signedOctad, evenNumerator, wordLift, indicator, bitLift, hiO, hiN]

theorem signedOctad_normSq {O N : Finset (Fin 24)} (hN : N ⊆ O) :
    LeechLattice.normSqNumerator (signedOctad O N) = 4 * (O.card : ℤ) := by
  unfold LeechLattice.normSqNumerator
  have hpoint : ∀ i : Fin 24,
      signedOctad O N i * signedOctad O N i = if i ∈ O then (4 : ℤ) else 0 := by
    intro i
    by_cases hiO : i ∈ O
    · by_cases hiN : i ∈ N <;> simp [signedOctad, hiO, hiN]
    · have hiN : i ∉ N := fun h => hiO (hN h)
      simp [signedOctad, hiO, hiN]
  rw [Finset.sum_congr rfl fun i _ => hpoint i, ← Finset.sum_filter]
  have hfilt : (Finset.univ.filter fun i : Fin 24 => i ∈ O) = O := by ext i; simp
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem signed_numerator_shell_iff {O N : Finset (Fin 24)} (hN : N ⊆ O) :
    (signedOctad O N ∈ numerator ∧ LeechLattice.normSqNumerator (signedOctad O N) = 32) ↔
      indicator O ∈ octads ∧ Even N.card := by
  constructor
  · rintro ⟨hmem, hnorm⟩
    rw [signedOctad_normSq hN] at hnorm
    have hO8 : O.card = 8 := by omega
    rcases hmem with ⟨c, hc, z, hz, heq⟩ | ⟨c, _, z, _, heq⟩
    · have hOeq : indicator O = c := by
        ext i
        have hi := congrFun heq i
        simp only [signedOctad, evenNumerator, wordLift] at hi
        have h2 : (if i ∈ O then (1 : ℤ) else 0) - 2 * (if i ∈ N then 1 else 0) =
            bitLift (c i) + 2 * z i := by omega
        have hc2 := congrArg (fun k : ℤ => (k : F₂)) h2
        have h20 : ((2 : ℤ) : F₂) = 0 := by decide
        have hi_bit : ((if i ∈ O then (1 : ℤ) else 0 : ℤ) : F₂) = indicator O i := by
          by_cases hiO : i ∈ O <;> simp [indicator, hiO]
        simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, bitLift_cast, h20, zero_mul,
          sub_zero, add_zero, hi_bit] at hc2
        exact hc2
      have hoct : indicator O ∈ octads :=
        (mem_octads_iff _).mpr ⟨(mem_code_iff_mem_codeSubmodule _).mpr (hOeq ▸ hc),
          by rw [hammingWeight_indicator, hO8]⟩
      have hz_eq : z = fun i => if i ∈ N then -1 else 0 := by
        ext i
        have hi := congrFun heq i
        have hbit : wordLift c i = if i ∈ O then 1 else 0 := by
          rw [← hOeq]
          by_cases hiO : i ∈ O <;> simp [wordLift, indicator, bitLift, hiO]
        simp only [signedOctad, evenNumerator, hbit] at hi
        by_cases hiN : i ∈ N <;> simp [hiN] at hi ⊢ <;> omega
      have hsum : coordinateSum z = -(N.card : ℤ) := by
        rw [hz_eq, coordinateSum, ← Finset.sum_filter]
        have hfilt : (Finset.univ.filter fun i : Fin 24 => i ∈ N) = N := by ext i; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [hsum] at hz
      rcases hz with ⟨k, hk⟩
      exact ⟨hoct, Nat.even_iff.mpr (by omega)⟩
    · exfalso
      have hi := congrFun heq ⟨0, by decide⟩
      simp only [signedOctad, oddNumerator] at hi
      omega
  · rintro ⟨hoct, hNeven⟩
    rcases (mem_octads_iff (indicator O)).mp hoct with ⟨hcode, hwt⟩
    have hmem_sub : indicator O ∈ codeSubmodule := (mem_code_iff_mem_codeSubmodule _).mp hcode
    have hO8 : O.card = 8 := by rwa [hammingWeight_indicator] at hwt
    let z : IntegerWord24 := fun i => if i ∈ N then -1 else 0
    have hsum : coordinateSum z = -(N.card : ℤ) := by
      simp only [z, coordinateSum, ← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun i : Fin 24 => i ∈ N) = N := by ext i; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul]
      ring
    have hz : Even (coordinateSum z) := by
      rw [hsum]
      rcases even_iff_two_dvd.mp hNeven with ⟨k, hk⟩
      refine ⟨-(k : ℤ), ?_⟩
      have hzk : (N.card : ℤ) = 2 * (k : ℤ) := by exact_mod_cast hk
      linarith
    refine ⟨?_, ?_⟩
    · rw [signedOctad_eq_evenNumerator]
      exact evenNumerator_mem hmem_sub hz
    · rw [signedOctad_normSq hN, hO8]
      norm_num

theorem signed_shell_iff {O N : Finset (Fin 24)} (hN : N ⊆ O) :
    scaledRealization (signedOctad O N) ∈ constructionBNormFourShell ↔
      indicator O ∈ octads ∧ Even N.card := by
  rw [← signed_numerator_shell_iff hN]
  constructor
  · rintro ⟨⟨a, ha, heq⟩, hnorm⟩
    have ha_eq : a = signedOctad O N := scaledRealization_injective heq
    subst ha_eq
    refine ⟨(_root_.InfoGeometry.Combinatorics.LeechLattice.numerator_iff_constructionBNumerator).mpr ha, ?_⟩
    exact numeratorNormSq_eq_32_of_scaledNormSq_eq_four _ hnorm
  · rintro ⟨hmem, hnorm⟩
    refine ⟨⟨signedOctad O N,
      (_root_.InfoGeometry.Combinatorics.LeechLattice.numerator_iff_constructionBNumerator).mp hmem, rfl⟩, ?_⟩
    rw [scaledRealization_normSq, hnorm]
    norm_num

theorem evenSubsets_card_eq_128 (O : Finset (Fin 24)) (hO : O.card = 8) :
    (O.powerset.filter fun N => Even N.card).card = 128 := by
  let _ : DecidableEq O := inferInstance
  have hcardO : Fintype.card O = 8 := by simp [hO]
  rw [← evenSignAssignment_card_of_card_eight hcardO]
  have heven_fn : ∀ N ∈ O.powerset.filter (fun N => Even N.card),
      Even (∑ i : O, if decide (i.1 ∈ N) then (1 : ℕ) else 0) := by
    intro N hN
    have hNO : N ⊆ O := Finset.mem_powerset.mp (Finset.mem_filter.mp hN).1
    have hNeven : Even N.card := (Finset.mem_filter.mp hN).2
    have hsum : (∑ i : O, if decide (i.1 ∈ N) then (1 : ℕ) else 0) = N.card := by
      have hbij : N.card = (Finset.univ.filter fun i : O => i.1 ∈ N).card := by
        symm
        refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
        · intro i hi; exact (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h; exact Subtype.ext h
        · intro x hx; exact ⟨⟨x, hNO hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      rw [hbij, Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i.1 ∈ N <;> simp [hi]
    rw [hsum]
    exact hNeven
  refine Finset.card_bij (fun N hN => ⟨fun i => decide (i.1 ∈ N), heven_fn N hN⟩) ?_ ?_ ?_
  · intro N _
    exact Finset.mem_univ _
  · intro N₁ hN1 N₂ hN2 heq
    have hN1O : N₁ ⊆ O := Finset.mem_powerset.mp (Finset.mem_filter.mp hN1).1
    have hN2O : N₂ ⊆ O := Finset.mem_powerset.mp (Finset.mem_filter.mp hN2).1
    ext x
    constructor
    · intro hx
      have hsub := congrFun (congrArg Subtype.val heq) ⟨x, hN1O hx⟩
      simp [hx] at hsub
      exact hsub
    · intro hx
      have hsub := congrFun (congrArg Subtype.val heq) ⟨x, hN2O hx⟩
      simp [hx] at hsub
      exact hsub
  · rintro ⟨s, hs⟩ _
    let N : Finset (Fin 24) := (Finset.univ.filter fun i : O => s i = true).image Subtype.val
    have hNO : N ⊆ O := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact i.2
    have hNcard : N.card = ∑ i : O, if s i then (1 : ℕ) else 0 := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_filter]
    have hNeven : Even N.card := by rwa [hNcard]
    refine ⟨N, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hNO, hNeven⟩, ?_⟩
    apply Subtype.ext
    funext i
    by_cases hsi : s i = true
    · simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right, decide_eq_true_eq, hsi]
      exact ⟨i.2, trivial⟩
    · have hsif : s i = false := Bool.eq_false_iff.mpr hsi
      simp only [N, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Subtype.exists, exists_and_right, exists_eq_right, hsif]
      rw [decide_eq_false_iff_not]
      rintro ⟨_, heq_t⟩
      simp at heq_t

/-! ### Odd-shell Type III mod-4 residue readout -/

/-- Mod-4 residue readout `v ↦ ((v - 1)/2 mod 2)` sending `1, -3 ↦ 0` and `3, -1 ↦ 1`. -/
def residueProj (v : IntegerWord24) : Word24 :=
  fun i => if v i % 4 = 1 then 0 else 1

theorem residueProj_oddShellVector (m : Message) (j : Fin 24) :
    residueProj (oddShellVector m j) = encode m := by
  ext i
  rw [residueProj, oddShellVector_apply]
  by_cases hij : i = j
  · subst i
    rcases f2_zero_or_one (encode m j) with h | h <;> simp [h]
  · rcases f2_zero_or_one (encode m i) with h | h <;> simp [hij, h]

theorem residueProj_add_four_mul (v z : IntegerWord24) :
    residueProj (fun i => v i + 4 * z i) = residueProj v := by
  ext i
  simp only [residueProj, show (v i + 4 * z i) % 4 = v i % 4 from by
    rw [show v i + 4 * z i = v i + z i * 4 by ring, Int.add_mul_emod_self_right]]

theorem residueProj_add_two_mul (v : IntegerWord24) (e : Word24) (hv : ∀ i, Odd (v i)) :
    residueProj (fun i => v i + 2 * bitLift (e i)) = residueProj v + e := by
  ext i
  simp only [residueProj, Pi.add_apply]
  have hmod : v i % 4 = 1 ∨ v i % 4 = 3 := by
    rcases hv i with ⟨k, hk⟩
    have h4 : (2 * k + 1) % 4 = 1 ∨ (2 * k + 1) % 4 = 3 := by omega
    rwa [hk]
  rcases f2_zero_or_one (e i) with he0 | he1
  · simp [he0, bitLift]
  · rcases hmod with h1 | h3
    · have hsum : (v i + 2) % 4 = 3 := by omega
      simp [he1, bitLift, h1, hsum]
    · have hsum : (v i + 2) % 4 = 1 := by omega
      simp [he1, bitLift, h3, hsum, F₂_add_self]

theorem oddShell_message_recovery_three_errors (m : Message) (j : Fin 24)
    (e : Word24) (he : hammingWeight e ≤ 3) (z : IntegerWord24) :
    decode (residueProj (fun i => oddShellVector m j i + 2 * bitLift (e i) + 4 * z i)) =
      some m := by
  have hodd : ∀ i, Odd (oddShellVector m j i) := by
    intro i
    rcases oddShellVector_coord_cases m j i with h | h | h | h <;> rw [h]
    · exact ⟨-2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
  have hadd :
      (fun i => oddShellVector m j i + 2 * bitLift (e i) + 4 * z i) =
        fun i => (fun k => oddShellVector m j k + 2 * bitLift (e k)) i + 4 * z i := rfl
  rw [hadd, residueProj_add_four_mul, residueProj_add_two_mul _ e hodd,
    residueProj_oddShellVector, ← lookup_eq_decode]
  have hlu : lookupDecode (encode m + e) = some (toSysMsg m) := by
    rw [change_of_basis_encode]
    exact lookupDecode_correct (toSysMsg m) e he
  rw [hlu]
  simp [toPolyMsg_toSysMsg]

theorem no_single_error_position_decoder :
    ¬ ∃ pos : Word24 → Fin 24, ∀ (m : Message) (j : Fin 24),
      pos (residueProj (oddShellVector m j)) = j := by
  rintro ⟨pos, hpos⟩
  have h0 := hpos 0 ⟨0, by decide⟩
  have h1 := hpos 0 ⟨1, by decide⟩
  rw [residueProj_oddShellVector] at h0 h1
  have h01 : (⟨0, by decide⟩ : Fin 24) = ⟨1, by decide⟩ := h0.symm.trans h1
  have hval := congrArg Fin.val h01
  norm_num at hval

end InfoGeometry.Combinatorics.LeechBall
