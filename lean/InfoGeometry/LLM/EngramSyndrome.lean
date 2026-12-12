/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayLookup
import InfoGeometry.LLM.EngramGolay
import InfoGeometry.Canonical.LeechBall

/-!
# Syndrome retrieval and signal domains for Engram

The systematic format exposes the two payloads directly. Relabeling the corrected
payload preserves every original local decision, including erasures.
-/

namespace InfoGeometry.LLM.Engram.Syndrome

open InfoGeometry.Combinatorics
open ExtendedBinaryGolay GolayDecoder GolaySystematic GolayLookup
open InfoGeometry.Canonical
open InfoGeometry.Canonical.GolayToLeech LeechLattice

def packet (x : ℕ) : Packet := (frame (bits (x % 4096)), frame (bits (x / 4096)))

def readWith (read : Word24 → Option Message) (w : Packet) : Option ℕ := do
  let lo ← read w.1
  let hi ← read w.2
  return number lo + 4096 * number hi

theorem packet_correct {x : ℕ} (hx : x < 2 ^ 24) {w : Packet}
    (lo : hammingDist (packet x).1 w.1 ≤ 3) (hi : hammingDist (packet x).2 w.2 ≤ 3) :
    readWith readSlot w = some x := by
  unfold packet at lo hi
  have h₀ : x % 4096 < 4096 := Nat.mod_lt _ (by decide)
  have h₁ : x / 4096 < 4096 := (Nat.div_lt_iff_lt_mul (by decide : 0 < 4096)).mpr hx
  simp [readWith, correct_frame lo, correct_frame hi, number_bits h₀, number_bits h₁,
    Nat.mod_add_div]

theorem legacy_packet (w : Packet) : readWith readPolynomial w = GolayDecoder.unpack w := by
  rw [show readPolynomial = GolayDecoder.decode from funext lookup_eq_decode]
  rfl

/-- Each step that feeds the original CRT decoder is preserved, even above radius. -/
theorem legacy_row (l : Bool) (b : Fin 3) (r : V41.Protected.Band) (i : Fin 8) :
    (readWith readPolynomial (r i)).filter (fun x => x < V41.modulus l b i) =
      V41.Protected.localRow l b r i := by
  rw [legacy_packet]
  rfl

/-- Casting binary weight to the prime field extracts its parity. -/
theorem weight_cast (e : Word24) : (hammingWeight e : F₂) = ∑ i, e i := by
  simp only [hammingWeight, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (by decide : ∀ a : F₂, ((if a ≠ 0 then 1 else 0 : ℕ) : F₂) = a) (e i)

theorem distance_parity (m : Message) (r : Word24) :
    (hammingDist (encode m) r : F₂) = ∑ i, r i := by
  have he : (∑ i, encode m i) = 0 := by
    have h := self_orthogonal _ one_mem_code (encode m)
      ((mem_code_iff_mem_codeSubmodule _).mpr ⟨m, rfl⟩)
    simpa [dot] using h
  rw [← weight_sub, weight_cast]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, he, sub_zero]

/-- A nonzero syndrome detects the error. A correcting receiver nonetheless
returns a wrong message for every error of weight five or seven. -/
theorem miscorrect_odd (u : Message) (e : Word24)
    (he : hammingWeight e = 5 ∨ hammingWeight e = 7) :
    syndrome (frame u + e) ≠ 0 ∧ ∃ v ≠ u, readSlot (frame u + e) = some v := by
  have hne : e ≠ 0 := by
    intro h
    have hz : hammingWeight e = 0 := by rw [h]; simp [hammingWeight]
    omega
  refine ⟨detect_seven (coefficients u) hne (by omega), ?_⟩
  have hd : hammingDist (frame u) (frame u + e) = hammingWeight e := by
    rw [← weight_sub, add_sub_cancel_left]
  cases h : readSlot (frame u + e) with
  | some v =>
    refine ⟨v, ?_, rfl⟩
    rintro rfl
    have := (slot_iff _ _).mp h
    omega
  | none =>
    obtain ⟨m, hm⟩ := (flagged_iff _).mp h
    have eq := (distance_parity (coefficients u) (frame u + e)).trans
      (distance_parity m (frame u + e)).symm
    change (hammingDist (frame u) (frame u + e) : F₂) = _ at eq
    rw [hd, hm] at eq
    exfalso
    rcases he with he | he <;> rw [he] at eq <;> exact (by decide : ¬ _) eq

/-- The systematic carrier also embeds in the full real decoder. -/
theorem continuous_slot (u : Message) (r : Fin 24 → ℝ)
    (h : LeechBall.errorSq (golayNumeratorLift (frame u)) r < 1) :
    LeechBall.decode r = some (golayNumeratorLift (frame u)) :=
  (LeechBall.decode_eq_some_iff _ _).mpr
    ⟨golayNumeratorLift_mem _ ⟨coefficients u, rfl⟩, h⟩

/-- Extract a candidate only from a canonical binary lift. Other lattice
points can be meaningful for a different codebook. -/
def payload (v : GolayConstructionA.IntegerWord24) : Option Message :=
  let u := low (fun i => if v i = 2 then 1 else 0)
  if golayNumeratorLift (frame u) = v then some u else none

theorem payload_iff (v : GolayConstructionA.IntegerWord24) (u : Message) :
    payload v = some u ↔ golayNumeratorLift (frame u) = v := by
  constructor
  · unfold payload
    dsimp only
    split
    · rename_i hv
      intro h
      rw [← Option.some.inj h]
      exact hv
    · simp
  · rintro rfl
    have he : (fun i => if golayNumeratorLift (frame u) i = 2 then (1 : F₂) else 0) = frame u := by
      funext i
      change (if 2 * bitLift (frame u i) + 4 * (0 : ℤ) = 2 then (1 : F₂) else 0) = frame u i
      exact (by decide : ∀ a : F₂, (if 2 * bitLift a + 4 * (0 : ℤ) = 2 then (1 : F₂) else 0) = a)
        (frame u i)
    simp only [payload, he, systematic, ↓reduceIte]

noncomputable def readReal (r : Fin 24 → ℝ) : Option Message :=
  (LeechBall.decode r).bind payload

theorem real_iff (r : Fin 24 → ℝ) (u : Message) :
    readReal r = some u ↔ LeechBall.errorSq (golayNumeratorLift (frame u)) r < 1 := by
  rw [readReal, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v, hv, hu⟩
    rw [(payload_iff v u).mp hu]
    exact ((LeechBall.decode_eq_some_iff r v).mp hv).2
  · exact fun h => ⟨_, continuous_slot u r h, (payload_iff _ u).mpr rfl⟩

end InfoGeometry.LLM.Engram.Syndrome
