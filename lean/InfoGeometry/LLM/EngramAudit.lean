/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramFusion

/-!
# Engram regression examples and public declaration audit

The numerical examples use alphabetical IDs for the PR's 77 tactic heads.
Their link to the corpus and the NumPy seed is checked by the accompanying
experiment. The Lean examples check the arithmetic on the displayed inputs.
-/

namespace InfoGeometry.LLM.Engram.Audit
open CausalNGramMemory

/-- A genuine pre-residue collision with positive, odd, distinct multipliers.
Both windows have the same oldest ID. No choice of extra moduli can help. -/
theorem xor_alias (p : Bool → Fin 8 → ℕ) :
    let m := Mixer.toy
    ([7, 0, 3] : List (Fin 8)) ≠ [7, 1, 0] ∧
      address width (key m p) [7, 0, 3] = address width (key m p) [7, 1, 0] := by
  refine ⟨by decide, ?_⟩
  funext h
  rw [address_apply, address_apply]
  rfl

/-- Layer 1 in the local experiment. The two occupied histories
(dsimp, congr) and (unfold, refine) share exactly this first row.
The next head separates them. -/
theorem training_alias :
    let m : Mixer ℕ := ⟨id, 0, 98618541057332899, 6228480543358743, 46276829213882645⟩
    let k := key m (demoPrimes false)
    let a := address width k [20, 13]
    let b := address width k [75, 53]
    (a (false, 0)).2 = 325383 ∧ a (false, 0) = b (false, 0) ∧
      a (false, 1) ≠ b (false, 1) := by
  decide

/-- Layer 15 in the local experiment. Two trigram heads alias the words,
the third separates them, and the first bigram head already differs. -/
theorem trigram_alias :
    let m : Mixer ℕ := ⟨id, 0, 37216251532061865, 72093123509569891, 69401768319702627⟩
    let k := key m (demoPrimes true)
    let a := address width k [41, 48, 69]
    let b := address width k [72, 71, 76]
    a (true, 0) = b (true, 0) ∧ a (true, 1) = b (true, 1) ∧
      a (true, 2) ≠ b (true, 2) ∧ a (false, 0) ≠ b (false, 0) := by
  decide

/-- Eleven matching tokens need not suffice. The lag-nine tap at time 11 sees
a trigram starting at time zero. Both hidden streams are identically zero. -/
theorem eleven_insufficient :
    let out := fun xs => Stream.lagProbe.output Mixer.toy (demoPrimes false)
      (fun row => row.2) xs (fun _ _ => 0) 11 ()
    out (0 :: List.replicate 11 0) < out (1 :: List.replicate 11 0) := by
  let v := fun xs => Stream.lagProbe.point Mixer.toy (demoPrimes false)
    (fun row => (row.2 : ℝ)) xs (fun _ _ => 0)
  let a : List (Fin 8) := 0 :: List.replicate 11 0
  let b : List (Fin 8) := 1 :: List.replicate 11 0
  have hv (xs : List (Fin 8)) (t : ℕ) :
      v xs t () = 2⁻¹ *
        ((Stream.atTime Mixer.toy (demoPrimes false) xs t (true, 0)).2 : ℝ) := by
    simp [v, Stream.point, Stream.value, Stream.score, Stream.lagProbe, rms, gate_zero]
  have ha : v a 2 () = 0 := by
    rw [hv, show (Stream.atTime Mixer.toy (demoPrimes false) a 2 (true, 0)).2 = 0 by decide]
    norm_num
  have hb : 0 < v b 2 () := by
    rw [hv, show (Stream.atTime Mixer.toy (demoPrimes false) b 2 (true, 0)).2 = 5 by decide]
    norm_num
  have he : v a 11 () = v b 11 () := by
    rw [hv, hv, show Stream.atTime Mixer.toy (demoPrimes false) a 11 (true, 0) =
        Stream.atTime Mixer.toy (demoPrimes false) b 11 (true, 0) by decide]
  have tap (xs : List (Fin 8)) :
      Stream.lagProbe.conv (v xs) 11 () =
        v xs 2 () / Real.sqrt ((v xs 2 ()) ^ 2 + 1 / 100000) := by
    unfold Stream.conv
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · norm_num [Stream.lagProbe, rms]
    · intro k _ hk
      simp [Stream.lagProbe, hk]
    · simp
  have za : Stream.lagProbe.conv (v a) 11 () = 0 := by rw [tap, ha, zero_div]
  have zb : 0 < Stream.lagProbe.conv (v b) 11 () := by rw [tap]; positivity
  let f := fun xs => Stream.lagProbe.conv (v xs) 11 ()
  change 0 + (v a 11 () + f a * Real.sigmoid (f a)) <
    0 + (v b 11 () + f b * Real.sigmoid (f b))
  have hz : f a = 0 := za
  rw [he, hz, zero_mul, add_zero, zero_add, zero_add]
  exact lt_add_of_pos_right _ (mul_pos zb (Real.sigmoid_pos _))

end InfoGeometry.LLM.Engram.Audit

open InfoGeometry.LLM.Engram

#print axioms Head
#print axioms demoPrimes
#print axioms Covers
#print axioms demo_covers
#print axioms three_insufficient
#print axioms recover
#print axioms recover_eq
#print axioms Mixer
#print axioms Mixer.toy
#print axioms Mixer.Fits
#print axioms Mixer.toy_fits
#print axioms Mixer.product_lt
#print axioms Mixer.sampled
#print axioms Mixer.sampled_fits
#print axioms Mixer.digit
#print axioms Mixer.pairMix
#print axioms Mixer.word
#print axioms Mixer.word_lt
#print axioms width
#print axioms key
#print axioms address_apply
#print axioms distinct_reads
#print axioms readWord
#print axioms readWord_eq
#print axioms signatureOf
#print axioms unpack
#print axioms unpack_eq
#print axioms address_eq_iff
#print axioms decode_iff
#print axioms matching_rows
#print axioms support_eq
#print axioms readFour
#print axioms readFour_eq
#print axioms before_action

#print axioms gate
#print axioms gate_bounds
#print axioms gate_zero
#print axioms gate_neg
#print axioms gate_small_pos
#print axioms gate_discontinuous
#print axioms rms
#print axioms InfoGeometry.LLM.Engram.Stream
#print axioms Stream.lagProbe
#print axioms Stream.affine
#print axioms Stream.score
#print axioms Stream.value
#print axioms Stream.value_zero_iff
#print axioms Stream.atTime
#print axioms Stream.point
#print axioms Stream.conv
#print axioms Stream.output
#print axioms Stream.conv_start
#print axioms Stream.output_eq
#print axioms Stream.prefetch
#print axioms Stream.output_of_signatures
#print axioms Stream.twelve_tokens

#print axioms Audit.xor_alias
#print axioms Audit.training_alias
#print axioms Audit.trigram_alias
#print axioms Audit.eleven_insufficient
