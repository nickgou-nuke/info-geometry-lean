/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayDecoder
import InfoGeometry.Canonical.GolayToLeech

/-!
# Hard decisions and nearest points of the Golay–Leech numerator

Distances below are in integer coordinates, before the factor 1 / √8.
A received binary word has a lift even when it is outside the code.
Nearest points can tie within one residue class.
-/

namespace InfoGeometry.Canonical.GolayLeechDecoder

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolayDecoder LeechLattice GolayToLeech
open GolayConstructionA (IntegerWord24)

def score (v : IntegerWord24) (r : Word24) : ℤ :=
  normSqNumerator (v - golayNumeratorLift r)

theorem mismatch_sum (c r : Word24) :
    (∑ i, if c i ≠ r i then (4 : ℤ) else 0) = 4 * hammingDist c r := by
  rw [← Finset.sum_filter]
  simp [hammingDist, mul_comm]

theorem lift_score (c r : Word24) :
    score (golayNumeratorLift c) r = 4 * hammingDist c r := by
  rw [← mismatch_sum, score, normSqNumerator]
  apply Finset.sum_congr rfl
  intro i _
  have aux : ∀ x y : F₂, (2 * bitLift x - 2 * bitLift y) * (2 * bitLift x - 2 * bitLift y)
      = if x ≠ y then 4 else 0 := by decide
  simpa only [Pi.sub_apply, golayNumeratorLift, evenNumerator, wordLift, Pi.zero_apply,
    mul_zero, add_zero] using aux (c i) (r i)

theorem scaled_distance (c r : Word24) :
    let v := scaledRealization (golayNumeratorLift c - golayNumeratorLift r)
    (∑ i, v i * v i) = (hammingDist c r : ℝ) / 2 := by
  dsimp only
  rw [scaledRealization_normSq, ← score, lift_score]
  push_cast
  ring

/-- Changing an even representative by multiples of four cannot bring
a disagreeing coordinate closer than two integral units. -/
theorem even_lower (c r : Word24) (z : IntegerWord24) :
    4 * (hammingDist c r : ℤ) ≤ score (evenNumerator c z) r := by
  rw [← mismatch_sum, score, normSqNumerator]
  apply Finset.sum_le_sum
  intro i _
  let d := 2 * bitLift (c i) + 4 * z i - 2 * bitLift (r i)
  have hd : (if c i ≠ r i then (4 : ℤ) else 0) ≤ d * d := by
    split
    · rename_i h
      have aux : ∀ x y : F₂, x ≠ y → bitLift x - bitLift y = 1 ∨
          bitLift x - bitLift y = -1 := by decide
      have he : d ≤ -2 ∨ 2 ≤ d := by
        have ht := aux (c i) (r i) h
        unfold d
        omega
      rcases he with he | he <;> nlinarith
    · exact mul_self_nonneg _
  simpa only [d, Pi.sub_apply, golayNumeratorLift, evenNumerator, wordLift, Pi.zero_apply,
    mul_zero, add_zero] using hd

/-- Every odd representative differs in all 24 coordinates. -/
theorem odd_lower (c r : Word24) (z : IntegerWord24) : 24 ≤ score (oddNumerator c z) r := by
  unfold score normSqNumerator
  calc
    (24 : ℤ) = ∑ _i : Fin 24, (1 : ℤ) := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      let d := (oddNumerator c z - golayNumeratorLift r) i
      have h : d ≤ -1 ∨ 1 ≤ d := by
        simp only [d, Pi.sub_apply, oddNumerator, golayNumeratorLift, evenNumerator, Pi.zero_apply]
        omega
      change 1 ≤ d * d
      rcases h with h | h <;> nlinarith

/-- A correctable observation admits the canonical lift as a closest point.
Every other point scoring as well must be in the very same even code class. -/
theorem closest_class {m : Message} {r : Word24}
    (h : hammingDist (encode m) r ≤ 3) {v : IntegerWord24} (hv : v ∈ numerator)
    (hle : score v r ≤ score (golayNumeratorLift (encode m)) r) :
    score v r = 4 * hammingDist (encode m) r ∧
      ∃ z, Even (coordinateSum z) ∧ v = evenNumerator (encode m) z := by
  rw [lift_score] at hle
  rcases hv with ⟨c, hc, z, hz, rfl⟩ | ⟨c, _, z, _, rfl⟩
  · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ((mem_code_iff_mem_codeSubmodule c).mpr hc)
    have lo := even_lower (encode n) r z
    have hn : n = m := Option.some.inj
      ((correct (m := n) (r := r) (by omega)).symm.trans (correct h))
    subst n
    exact ⟨le_antisymm hle lo, z, hz, rfl⟩
  · have ho := odd_lower c r z
    omega

theorem attains_minimum {m : Message} {r : Word24} (h : hammingDist (encode m) r ≤ 3) :
    golayNumeratorLift (encode m) ∈ numerator ∧
      ∀ v ∈ numerator, score (golayNumeratorLift (encode m)) r ≤ score v r := by
  refine ⟨golayNumeratorLift_mem _ ⟨m, rfl⟩, ?_⟩
  intro v hv
  by_contra! hi
  exact hi.ne ((closest_class h hv hi.le).1.trans (lift_score _ _).symm)

/-- The binary decoder accepts precisely the hard inputs with an integral
numerator within squared distance 12, or 3/2 after normalization. -/
theorem accepts_iff_near (r : Word24) :
    (∃ m, GolayDecoder.decode r = some m) ↔ ∃ v ∈ numerator, score v r ≤ 12 := by
  constructor
  · rintro ⟨m, hm⟩
    have hd := (accepted_iff _ _).mp hm
    refine ⟨_, (attains_minimum hd).1, ?_⟩
    rw [lift_score]
    omega
  · rintro ⟨v, (⟨c, hc, z, _, rfl⟩ | ⟨c, _, z, _, rfl⟩), hv⟩
    · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp ((mem_code_iff_mem_codeSubmodule c).mpr hc)
      have lo := even_lower (encode m) r z
      exact ⟨m, correct (by omega)⟩
    · have ho := odd_lower c r z
      omega

end InfoGeometry.Canonical.GolayLeechDecoder
