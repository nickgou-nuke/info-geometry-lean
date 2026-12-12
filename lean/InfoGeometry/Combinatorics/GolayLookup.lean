/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolaySystematic
import InfoGeometry.Combinatorics.GolayPuncture

/-!
# A syndrome table for both message conventions

A table entry returns the only error of weight at most three with the
requested syndrome, or an erasure. The extensional table is specified by
finite sets. Its value can be precomputed independently of the received word.
-/

namespace InfoGeometry.Combinatorics.GolayLookup

open ExtendedBinaryGolay GolaySystematic GolayPuncture

def short : Finset Word24 := Finset.univ.filter fun e => hammingWeight e ≤ 3

def occupied : Finset Message := short.image syndrome

def emptySlots : Finset Message := Finset.univ \ occupied

theorem occupied_card : occupied.card = 2325 := by
  unfold occupied
  rw [Finset.card_image_of_injOn]
  · exact card_short24
  · intro e he f hf
    exact syndrome_unique (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2

theorem empty_card : emptySlots.card = 1771 := by
  rw [emptySlots, Finset.card_sdiff_of_subset (Finset.subset_univ _), occupied_card,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  decide

theorem mem_empty (s : Message) :
    s ∈ emptySlots ↔ ∀ e : Word24, hammingWeight e ≤ 3 → syndrome e ≠ s := by
  rw [emptySlots, Finset.mem_sdiff, and_iff_right (Finset.mem_univ s), occupied,
    Finset.mem_image]
  constructor
  · exact fun h e hw hs => h ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hs⟩
  · rintro h ⟨e, he, hs⟩
    exact h e (Finset.mem_filter.mp he).2 hs

def bucket (s : Message) : Finset Word24 := short.filter fun e => syndrome e = s

def leader (s : Message) : Option Word24 :=
  if (bucket s).Nonempty then some (∑ e ∈ bucket s, e) else none

theorem bucket_spec (s : Message) (e : Word24) :
    e ∈ bucket s ↔ hammingWeight e ≤ 3 ∧ syndrome e = s := by
  rw [bucket, Finset.mem_filter, short, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]

theorem leader_hit {e : Word24} (h : hammingWeight e ≤ 3) :
    leader (syndrome e) = some e := by
  have he : bucket (syndrome e) = {e} := by
    ext f
    rw [bucket_spec, Finset.mem_singleton]
    exact ⟨fun hf => syndrome_unique hf.1 h hf.2, by rintro rfl; exact ⟨h, rfl⟩⟩
  simp [leader, he]

theorem leader_spec (s : Message) (e : Word24) :
    leader s = some e ↔ hammingWeight e ≤ 3 ∧ syndrome e = s := by
  refine ⟨fun he => ?_, fun ⟨hw, hs⟩ => hs ▸ leader_hit hw⟩
  by_cases h : (bucket s).Nonempty
  · obtain ⟨f, hf⟩ := h
    obtain ⟨hw, hs⟩ := (bucket_spec s f).mp hf
    subst s
    rw [leader_hit hw] at he
    cases he
    exact ⟨hw, rfl⟩
  · simp [leader, h] at he

theorem erasure_iff (s : Message) : leader s = none ↔ s ∈ emptySlots := by
  rw [mem_empty]
  constructor
  · intro h e he hs
    subst s
    rw [leader_hit he] at h
    contradiction
  · intro h
    cases he : leader s with
    | none => rfl
    | some e =>
      obtain ⟨hw, hs⟩ := (leader_spec s e).mp he
      exact (h e hw hs).elim

/-- Correct with one table read, then extract the original low twelve bits. -/
def readSlot (r : Word24) : Option Message :=
  (leader (syndrome r)).map fun e => low (r - e)

/-- Relabel after correction for the existing polynomial-format packets. -/
def readPolynomial (r : Word24) : Option Message := (readSlot r).map coefficients

theorem weight_sub (r c : Word24) : hammingWeight (r - c) = hammingDist c r := by
  rw [hammingDist_eq_hammingNorm, add_comm, ← sub_eq_add_neg]
  rfl

theorem correct_frame {u : Message} {r : Word24} (h : hammingDist (frame u) r ≤ 3) :
    readSlot r = some u := by
  have hw : hammingWeight (r - frame u) ≤ 3 := by rw [weight_sub]; exact h
  have hs : syndrome (frame u) = 0 := (zero_iff _).mpr ⟨coefficients u, rfl⟩
  have hit := leader_hit hw
  rw [syndrome_sub, hs, sub_zero] at hit
  simp [readSlot, hit, systematic]

theorem slot_iff (r : Word24) (u : Message) :
    readSlot r = some u ↔ hammingDist (frame u) r ≤ 3 := by
  refine ⟨fun h => ?_, correct_frame⟩
  unfold readSlot at h
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hw, hs⟩ := (leader_spec _ _).mp he
  have hc : r - e ∈ codeSubmodule := (zero_iff _).mp (by rw [syndrome_sub, hs, sub_self])
  rw [frame_low _ hc, ← weight_sub, sub_sub_cancel]
  exact hw

/-- Agreement on all received words, including every uncorrectable syndrome. -/
theorem lookup_eq_decode (r : Word24) : readPolynomial r = GolayDecoder.decode r := by
  apply Option.ext
  intro m
  rw [readPolynomial, Option.map_eq_some_iff, GolayDecoder.accepted_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (slot_iff r u).mp hu
  · intro h
    refine ⟨low (encode m), ?_, coefficients_low m⟩
    rw [slot_iff, frame, coefficients_low]
    exact h

/-- A flagged observation has a codeword at distance exactly four. -/
theorem flagged_iff (r : Word24) :
    readSlot r = none ↔ ∃ m, hammingDist (encode m) r = 4 := by
  have h : readSlot r = none ↔ GolayDecoder.decode r = none := by
    rw [← lookup_eq_decode, readPolynomial, Option.map_eq_none_iff]
  rw [h]
  constructor
  · intro hn
    obtain ⟨m, hm⟩ := covering_four r
    have hi : ¬ hammingDist (encode m) r ≤ 3 := fun he => by
      rw [GolayDecoder.correct he] at hn
      contradiction
    exact ⟨m, by omega⟩
  · rintro ⟨m, hm⟩
    exact GolayDecoder.reject_four hm

end InfoGeometry.Combinatorics.GolayLookup
