/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LeechBall
import InfoGeometry.Routing.EngramConditionalMemory
import Mathlib.Tactic

/-!
# Engram–Golay–Leech Address Codec, Packet Recovery, and Channel Probabilities

Implements the systematic and legacy Golay address framing, binary radius-3 syndrome
decoding, continuous Leech lattice unit-ball decoding (`real_iff`), codebook rejection
(`readReal_rejects_nonCodebook`), binary-lift drift immunity at squared radius `≤ 3/2`,
two-half `AddressPacket` recovery, deterministic hash lookup reconstruction via
`EngramConditionalMemory.deterministic_lookup_mul_apply`, and exact memory-channel
probabilities `pCorrect` and `pUndetected`.
-/

namespace InfoGeometry.Routing.EngramSyndrome

open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Combinatorics.GolayConstructionA
open InfoGeometry.Combinatorics.LeechLattice
open InfoGeometry.Combinatorics.LeechEvenIntegral
open InfoGeometry.Canonical.GolayToLeech
open InfoGeometry.Combinatorics.GolaySystematic
open InfoGeometry.Combinatorics.GolayPuncture
open InfoGeometry.Combinatorics.GolayLookup
open InfoGeometry.Combinatorics.GolayOctads
open InfoGeometry.Combinatorics.LeechBall
open InfoGeometry.Routing.EngramConditionalMemory
open DeterministicArgmaxAttention
open scoped BigOperators

set_option autoImplicit false

/-- Canonical systematic 24-bit Golay address frame. -/
def frame (u : Message) : Word24 :=
  sysEncode u

/-- Legacy polynomial-basis 24-bit Golay address frame. -/
def legacyFrame (m : Message) : Word24 :=
  encode m

theorem frame_mem_codeSubmodule (u : Message) : frame u ∈ codeSubmodule :=
  (mem_codeSubmodule_iff_exists_sysEncode (frame u)).mpr ⟨u, rfl⟩

theorem frame_mem_code (u : Message) : frame u ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code :=
  (mem_code_iff_mem_codeSubmodule (frame u)).mpr (frame_mem_codeSubmodule u)

theorem frame_basisEquiv (m : Message) : frame (toSysMsg m) = legacyFrame m :=
  (change_of_basis_encode m).symm

theorem legacyFrame_basisEquiv (u : Message) : legacyFrame (toPolyMsg u) = frame u :=
  rfl

theorem frame_injective : Function.Injective frame :=
  sysEncode_injective

/-- Binary memory channel decoder returning the unique 12-bit systematic address within radius 3. -/
def readBinary (r : Word24) : Option Message :=
  lookupDecode r

theorem readBinary_eq_some_iff (r : Word24) (u : Message) :
    readBinary r = some u ↔ Combinatorics.GolayPuncture.hammingDist r (frame u) ≤ 3 :=
  lookupDecode_eq_some_iff r u

theorem readBinary_correct (u : Message) (e : Word24) (he : hammingWeight e ≤ 3) :
    readBinary (frame u + e) = some u :=
  lookupDecode_correct u e he

theorem readBinary_erasure_iff (r : Word24) :
    readBinary r = none ↔ syndrome r ∈ ambiguousSyndromes :=
  lookupDecode_erasure_iff r

theorem readBinary_eq_legacy_decode (r : Word24) :
    (readBinary r).map toPolyMsg = decode r :=
  lookup_eq_decode r

theorem readBinary_add_frame (r : Word24) (u₀ : Message) :
    readBinary (r + frame u₀) = Option.map (· + u₀) (readBinary r) := by
  cases h : readBinary r with
  | none =>
    have hr : syndrome r ∈ ambiguousSyndromes := (readBinary_erasure_iff r).mp h
    rw [Option.map_none, readBinary_erasure_iff]
    simpa [frame, syndrome_add, syndrome_sysEncode, add_zero] using hr
  | some v =>
    rw [Option.map_some, readBinary_eq_some_iff]
    have hv := (readBinary_eq_some_iff r v).mp h
    unfold Combinatorics.GolayPuncture.hammingDist at hv ⊢
    have hsum : (r + frame u₀) + frame (v + u₀) = r + frame v := by
      simp only [frame, sysEncode_add]
      calc
        (r + sysEncode u₀) + (sysEncode v + sysEncode u₀)
          = (r + sysEncode v) + (sysEncode u₀ + sysEncode u₀) := by ac_rfl
        _ = r + sysEncode v := by rw [word24_add_self, add_zero]
    rw [hsum]
    exact hv

/-- Continuous real-valued Leech channel decoder verified against the canonical Golay codebook. -/
noncomputable def readReal (r : Fin 24 → ℝ) : Option Message :=
  if h : ∃ u : Message, errorSq (golayNumeratorLift (frame u)) r < 1 then
    some (Classical.choose h)
  else
    none

theorem real_iff (r : Fin 24 → ℝ) (u : Message) :
    readReal r = some u ↔ errorSq (golayNumeratorLift (frame u)) r < 1 := by
  unfold readReal
  split_ifs with h
  · constructor
    · intro heq
      have hu : Classical.choose h = u := Option.some.inj heq
      rw [← hu]
      exact Classical.choose_spec h
    · intro herr
      have hspec := Classical.choose_spec h
      have hv1 : golayNumeratorLift (frame (Classical.choose h)) ∈ numerator :=
        golayNumeratorLift_mem _ (frame_mem_codeSubmodule _)
      have hv2 : golayNumeratorLift (frame u) ∈ numerator :=
        golayNumeratorLift_mem _ (frame_mem_codeSubmodule _)
      have hlift : golayNumeratorLift (frame (Classical.choose h)) = golayNumeratorLift (frame u) :=
        eq_of_errorSq_lt_one hv1 hv2 hspec herr
      have hframe : frame (Classical.choose h) = frame u := by
        ext i
        have hi := congrFun hlift i
        have hi' : 2 * bitLift (frame (Classical.choose h) i) = 2 * bitLift (frame u i) := by
          simpa [golayNumeratorLift, evenNumerator, wordLift] using hi
        have hbit : bitLift (frame (Classical.choose h) i) = bitLift (frame u i) := by omega
        have hcast := congrArg (fun k : ℤ => (k : F₂)) hbit
        simpa [bitLift_cast] using hcast
      exact congrArg some (frame_injective hframe)
  · constructor
    · intro heq; cases heq
    · intro herr
      exact (h ⟨u, herr⟩).elim

theorem readReal_none_iff (r : Fin 24 → ℝ) :
    readReal r = none ↔ ∀ u : Message, 1 ≤ errorSq (golayNumeratorLift (frame u)) r := by
  unfold readReal
  split_ifs with h
  · constructor
    · intro heq; cases heq
    · intro hge
      rcases h with ⟨u, hu⟩
      linarith [hge u]
  · constructor
    · intro _ u
      by_contra hlt
      exact h ⟨u, by linarith⟩
    · intro _; rfl

theorem readReal_add_perturbation (u : Message) {η : Fin 24 → ℝ}
    (hη : (∑ i : Fin 24, η i * η i) < 1) :
    readReal (fun i => scaledRealization (golayNumeratorLift (frame u)) i + η i) = some u := by
  rw [real_iff, errorSq_add_perturbation]
  exact hη

theorem readReal_erasure_brake (r : Fin 24 → ℝ)
    (houtside : ∀ u : Message, 1 ≤ errorSq (golayNumeratorLift (frame u)) r) :
    readReal r = none :=
  (readReal_none_iff r).mpr houtside

theorem readReal_rejects_nonCodebook (r : Fin 24 → ℝ) {v : IntegerWord24}
    (hleech : decodeLeech r = some v) (hnot : ∀ u : Message, v ≠ golayNumeratorLift (frame u)) :
    readReal r = none := by
  rw [decodeLeech_eq_some_iff] at hleech
  rw [readReal_none_iff]
  intro u
  by_contra hlt
  have hlt1 : errorSq (golayNumeratorLift (frame u)) r < 1 := by linarith
  have hmem : golayNumeratorLift (frame u) ∈ numerator :=
    golayNumeratorLift_mem _ (frame_mem_codeSubmodule _)
  exact hnot u (eq_of_errorSq_lt_one hleech.1 hmem hleech.2 hlt1)

theorem readReal_binaryLift_iff (w : Word24) (u : Message) :
    readReal (scaledRealization (golayNumeratorLift w)) = some u ↔
      Combinatorics.GolayPuncture.hammingDist w (frame u) ≤ 1 := by
  rw [real_iff, Combinatorics.GolayPuncture.hammingDist_comm,
    ← errorSq_golayNumeratorLift_lt_one_iff]

theorem binaryLift_channel_drift_immunity (w : Word24) (u : Message) :
    errorSq (golayNumeratorLift (frame u)) (scaledRealization (golayNumeratorLift w)) ≤ (3 / 2 : ℝ) ↔
      readBinary w = some u := by
  rw [errorSq_golayNumeratorLift_le_three_halves_iff, Combinatorics.GolayPuncture.hammingDist_comm,
    readBinary_eq_some_iff]

theorem readReal_binaryLift_add_frame (w : Word24) (u₀ : Message) :
    readReal (scaledRealization (golayNumeratorLift (w + frame u₀))) =
      Option.map (· + u₀) (readReal (scaledRealization (golayNumeratorLift w))) := by
  cases h : readReal (scaledRealization (golayNumeratorLift w)) with
  | none =>
    rw [readReal_none_iff] at h
    rw [Option.map_none, readReal_none_iff]
    intro u
    by_contra hlt
    have hlt1 : errorSq (golayNumeratorLift (frame u))
        (scaledRealization (golayNumeratorLift (w + frame u₀))) < 1 := by linarith
    rw [errorSq_golayNumeratorLift_lt_one_iff] at hlt1
    have hdist : Combinatorics.GolayPuncture.hammingDist (frame (u + u₀)) w ≤ 1 := by
      unfold Combinatorics.GolayPuncture.hammingDist at hlt1 ⊢
      have hsum : frame (u + u₀) + w = frame u + (w + frame u₀) := by
        simp only [frame, sysEncode_add]
        ac_rfl
      rw [hsum]
      exact hlt1
    have h1 := (errorSq_golayNumeratorLift_lt_one_iff (frame (u + u₀)) w).mpr hdist
    linarith [h (u + u₀)]
  | some v =>
    rw [Option.map_some, readReal_binaryLift_iff]
    have hv := (readReal_binaryLift_iff w v).mp h
    unfold Combinatorics.GolayPuncture.hammingDist at hv ⊢
    have hsum : (w + frame u₀) + frame (v + u₀) = w + frame v := by
      simp only [frame, sysEncode_add]
      calc
        (w + sysEncode u₀) + (sysEncode v + sysEncode u₀)
          = (w + sysEncode v) + (sysEncode u₀ + sysEncode u₀) := by ac_rfl
        _ = w + sysEncode v := by rw [word24_add_self, add_zero]
    rw [hsum]
    exact hv

/-! ### Two-half 24-bit address packets -/

/-- Two-half address packet storing 24 information bits across two 24-bit Golay codewords. -/
@[ext]
structure AddressPacket where
  left : Message
  right : Message
  deriving DecidableEq

/-- Binary packet encoder producing two 24-bit Golay frames. -/
def encodePacketBinary (p : AddressPacket) : Word24 × Word24 :=
  (frame p.left, frame p.right)

/-- Binary packet decoder with 3-bit-per-half error recovery. -/
def decodePacketBinary (r₁ r₂ : Word24) : Option AddressPacket :=
  match readBinary r₁, readBinary r₂ with
  | some u₁, some u₂ => some ⟨u₁, u₂⟩
  | _, _ => none

theorem decodePacketBinary_correct (p : AddressPacket) (e₁ e₂ : Word24)
    (he1 : hammingWeight e₁ ≤ 3) (he2 : hammingWeight e₂ ≤ 3) :
    decodePacketBinary (frame p.left + e₁) (frame p.right + e₂) = some p := by
  unfold decodePacketBinary
  rw [readBinary_correct p.left e₁ he1, readBinary_correct p.right e₂ he2]

/-- Real-valued Leech packet decoder with open-unit-ball-per-half recovery. -/
noncomputable def decodePacketReal (r₁ r₂ : Fin 24 → ℝ) : Option AddressPacket :=
  match readReal r₁, readReal r₂ with
  | some u₁, some u₂ => some ⟨u₁, u₂⟩
  | _, _ => none

theorem decodePacketReal_correct (p : AddressPacket) (r₁ r₂ : Fin 24 → ℝ)
    (h1 : errorSq (golayNumeratorLift (frame p.left)) r₁ < 1)
    (h2 : errorSq (golayNumeratorLift (frame p.right)) r₂ < 1) :
    decodePacketReal r₁ r₂ = some p := by
  have hr1 : readReal r₁ = some p.left := (real_iff r₁ p.left).mpr h1
  have hr2 : readReal r₂ = some p.right := (real_iff r₂ p.right).mpr h2
  simp [decodePacketReal, hr1, hr2]

/-! ### Bridge to EngramConditionalMemory deterministic lookup -/

theorem engram_binary_lookup_recovered {n m d : ℕ} [NeZero m]
    (h : Fin n → Fin m) (slotKey : Fin m → Message) (slotOfMsg : Message → Fin m)
    (hinv : ∀ b : Fin m, slotOfMsg (slotKey b) = b)
    (recv : Fin n → Word24)
    (herr : ∀ t : Fin n, Combinatorics.GolayPuncture.hammingDist (recv t) (frame (slotKey (h t))) ≤ 3)
    (W : Matrix (Fin m) (Fin d) ℝ) (t : Fin n) (k : Fin d) :
    let hRec : Fin n → Fin m := fun s => ((readBinary (recv s)).map slotOfMsg).getD ⟨0, NeZero.pos m⟩
    (deterministicAttention hRec * W) t k = W (h t) k := by
  intro hRec
  have hEq : hRec = h := by
    funext s
    have hrs : readBinary (recv s) = some (slotKey (h s)) :=
      (readBinary_eq_some_iff (recv s) (slotKey (h s))).mpr (herr s)
    simp [hRec, hrs, hinv]
  rw [hEq]
  exact deterministic_lookup_mul_apply h W t k

theorem engram_real_lookup_recovered {n m d : ℕ} [NeZero m]
    (h : Fin n → Fin m) (slotKey : Fin m → Message) (slotOfMsg : Message → Fin m)
    (hinv : ∀ b : Fin m, slotOfMsg (slotKey b) = b)
    (r : Fin n → (Fin 24 → ℝ))
    (herr : ∀ t : Fin n, errorSq (golayNumeratorLift (frame (slotKey (h t)))) (r t) < 1)
    (W : Matrix (Fin m) (Fin d) ℝ) (t : Fin n) (k : Fin d) :
    let hRec : Fin n → Fin m := fun s => ((readReal (r s)).map slotOfMsg).getD ⟨0, NeZero.pos m⟩
    (deterministicAttention hRec * W) t k = W (h t) k := by
  intro hRec
  have hEq : hRec = h := by
    funext s
    have hrs : readReal (r s) = some (slotKey (h s)) :=
      (real_iff (r s) (slotKey (h s))).mpr (herr s)
    simp [hRec, hrs, hinv]
  rw [hEq]
  exact deterministic_lookup_mul_apply h W t k

/-! ### Memory channel recovery and undetected-error polynomials -/

/-- Exact probability of correct radius-3 recovery on a BSC(`p`). -/
def pCorrect (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 4, (Nat.choose 24 k : ℝ) * p ^ k * (1 - p) ^ (24 - k)

/-- Exact probability of an undetected nonzero codeword error on a BSC(`p`). -/
noncomputable def pUndetected (p : ℝ) : ℝ :=
  ∑ c ∈ code with c ≠ 0, p ^ hammingWeight c * (1 - p) ^ (24 - hammingWeight c)

theorem pCorrect_eq (p : ℝ) :
    pCorrect p =
      (1 - p) ^ 24 + 24 * p * (1 - p) ^ 23 +
        276 * p ^ 2 * (1 - p) ^ 22 + 2024 * p ^ 3 * (1 - p) ^ 21 := by
  unfold pCorrect
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  have hc0 : Nat.choose 24 0 = 1 := by decide
  have hc1 : Nat.choose 24 1 = 24 := by decide
  have hc2 : Nat.choose 24 2 = 276 := by decide
  have hc3 : Nat.choose 24 3 = 2024 := by
    have hm := Nat.descFactorial_eq_factorial_mul_choose 24 3
    have hd : Nat.descFactorial 24 3 = 24 * 23 * 22 := by
      simp [Nat.descFactorial_succ, Nat.descFactorial_zero]
    have hf : Nat.factorial 3 = 6 := by decide
    rw [hd, hf] at hm
    omega
  rw [hc0, hc1, hc2, hc3]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one]
  ring

theorem pUndetected_eq (p : ℝ) :
    pUndetected p =
      759 * p ^ 8 * (1 - p) ^ 16 + 2576 * p ^ 12 * (1 - p) ^ 12 +
        759 * p ^ 16 * (1 - p) ^ 8 + p ^ 24 := by
  unfold pUndetected
  have hmap : ∀ c ∈ code.filter (fun c : Word24 => c ≠ 0),
      hammingWeight c ∈ ({8, 12, 16, 24} : Finset ℕ) := by
    intro c hc
    have hcode : c ∈ InfoGeometry.Combinatorics.ExtendedBinaryGolay.code := (Finset.mem_filter.mp hc).1
    have hne : c ≠ 0 := (Finset.mem_filter.mp hc).2
    rcases Finset.mem_image.mp hcode with ⟨m, -, rfl⟩
    have hw := encoded_weight_data.2.2.2.2.2 m
    have hw_ne0 : hammingWeight (encode m) ≠ 0 :=
      Nat.ne_of_gt (hammingWeight_pos hne)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with h0 | h8 | h12 | h16 | h24
    · exact (hw_ne0 h0).elim
    · exact Or.inl h8
    · exact Or.inr (Or.inl h12)
    · exact Or.inr (Or.inr (Or.inl h16))
    · exact Or.inr (Or.inr (Or.inr h24))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hfilt_eq : ∀ k ∈ ({8, 12, 16, 24} : Finset ℕ),
      (code.filter (fun c : Word24 => c ≠ 0)).filter (fun c => hammingWeight c = k) =
        code.filter (fun c => hammingWeight c = k) := by
    intro k hk
    ext c
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    constructor
    · rintro ⟨⟨hc, _⟩, hwt⟩
      exact ⟨hc, hwt⟩
    · rintro ⟨hc, hwt⟩
      refine ⟨⟨hc, ?_⟩, hwt⟩
      intro h0
      rw [h0, show hammingWeight (0 : Word24) = 0 by simp [hammingWeight]] at hwt
      rcases hk with rfl | rfl | rfl | rfl <;> omega
  have hsum_k : ∀ k ∈ ({8, 12, 16, 24} : Finset ℕ),
      (∑ c ∈ (code.filter (fun c : Word24 => c ≠ 0)) with hammingWeight c = k,
          p ^ hammingWeight c * (1 - p) ^ (24 - hammingWeight c)) =
        (weightCount k : ℝ) * (p ^ k * (1 - p) ^ (24 - k)) := by
    intro k hk
    have hf := hfilt_eq k hk
    change (∑ c ∈ (code.filter (fun c : Word24 => c ≠ 0)).filter (fun c => hammingWeight c = k),
        p ^ hammingWeight c * (1 - p) ^ (24 - hammingWeight c)) = _
    rw [hf]
    calc
      (∑ c ∈ code.filter (fun c => hammingWeight c = k),
          p ^ hammingWeight c * (1 - p) ^ (24 - hammingWeight c))
        = ∑ _c ∈ code.filter (fun c => hammingWeight c = k),
            (p ^ k * (1 - p) ^ (24 - k) : ℝ) := by
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [(Finset.mem_filter.mp hc).2]
      _ = (weightCount k : ℝ) * (p ^ k * (1 - p) ^ (24 - k)) := by
          have sum_const_real : ∀ (S : Finset Word24) (c : ℝ),
              (∑ _x ∈ S, c) = (S.card : ℝ) * c := fun S c => by
            rw [Finset.sum_const, nsmul_eq_mul]
          exact sum_const_real (code.filter fun c => hammingWeight c = k) _
  have h8 : (8 : ℕ) ∉ ({12, 16, 24} : Finset ℕ) := by decide
  have h12 : (12 : ℕ) ∉ ({16, 24} : Finset ℕ) := by decide
  have h16 : (16 : ℕ) ∉ ({24} : Finset ℕ) := by decide
  rw [Finset.sum_insert h8, Finset.sum_insert h12, Finset.sum_insert h16, Finset.sum_singleton]
  rw [hsum_k 8 (by decide), hsum_k 12 (by decide), hsum_k 16 (by decide), hsum_k 24 (by decide)]
  rw [weightCount_eight, weightCount_twelve, weightCount_sixteen, weightCount_twentyfour]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  ring

end InfoGeometry.Routing.EngramSyndrome
