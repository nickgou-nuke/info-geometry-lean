/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.GolayDecoder
import InfoGeometry.LLM.EngramOverlap

/-!
# Bit error correction for Engram addresses

Each packet protects one local residue, with the head and offset known.
For one mixed word, retain the raw packets even after a decoder flags a half.
Check the total bit distance of every re-encoded CRT candidate.
-/

namespace InfoGeometry.LLM.Engram.V41.Protected
open InfoGeometry.Combinatorics.GolayDecoder

abbrev Band := Fin 8 → Packet

/-- Full Hamming distance across the 384 transmitted bits. -/
def distance (u v : Band) : ℕ := ∑ i, cost (u i) (v i)

theorem triangle (u v w : Band) : distance u w ≤ distance u v + distance w v := by
  unfold distance
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => cost_triangle _ _ _

variable (l : Bool) (b : Fin 3)

theorem fits24 : ∀ i, modulus l b i ≤ 2 ^ 24 := by
  cases l <;> fin_cases b <;> decide

theorem residue_lt (x : ℕ) (i : Fin 8) : residues l b x i < 2 ^ 24 :=
  (Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 16000000) ((layout l b).1 i))).trans_le
    (fits24 l b i)

def send (x : ℕ) : Band := fun i => pack (residues l b x i)

/-- A lower bound on the concatenated minimum distance, with no independence
assumption on the errors. -/
theorem separation {x y : ℕ} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63) (hne : x ≠ y) :
    48 ≤ distance (send l b x) (send l b y) := by
  have h := distance_lower l b hx hy hne
  calc
    48 ≤ hammingDist (residues l b x) (residues l b y) * 8 := by omega
    _ = ∑ i, if residues l b x i ≠ residues l b y i then 8 else 0 := by
      rw [← Finset.sum_filter]; simp [hammingDist]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      split
      · exact cost_lower (residue_lt l b x i) (residue_lt l b y i) (by assumption)
      · exact Nat.zero_le _

theorem unique_word_bits {x y : ℕ} (hx : x < 2 ^ 63) (hy : y < 2 ^ 63)
    (r : Band) (h : distance (send l b x) r + distance (send l b y) r < 48) : x = y := by
  by_contra hn
  exact (separation l b hx hy hn).not_gt ((triangle _ r _).trans_lt h)

/-- A decoded residue outside its known table becomes an erasure. -/
def localRow (r : Band) (i : Fin 8) : Option ℕ :=
  (InfoGeometry.Combinatorics.GolayDecoder.unpack (r i)).filter fun n => n < modulus l b i

theorem three_correct {x : ℕ} {r : Band} (hd : distance (send l b x) r ≤ 23) :
    2 < (Finset.univ.filter fun i => localRow l b r i = some (residues l b x i)).card := by
  let p := fun i => localRow l b r i = some (residues l b x i)
  have h : (Finset.univ.filter fun i => ¬ p i).card * 4 ≤ distance (send l b x) r := by
    calc
      _ = ∑ i, if ¬ p i then 4 else 0 := by rw [← Finset.sum_filter]; simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i _
        split
        · rename_i he
          by_contra! low
          unfold cost at low
          have a : InfoGeometry.Combinatorics.GolayDecoder.unpack (r i) = some (residues l b x i) :=
            unpack_correct (residue_lt l b x i)
              ((Nat.le_add_right _ _).trans (Nat.le_of_lt_succ low))
              ((Nat.le_add_left _ _).trans (Nat.le_of_lt_succ low))
          have lt : residues l b x i < modulus l b i :=
            Nat.mod_lt _ (lt_of_lt_of_le (by decide : 0 < 16000000) ((layout l b).1 i))
          exact he (by simp [p, localRow, a, lt])
        · exact Nat.zero_le _
  replace h := h.trans hd
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) p
  rw [Finset.card_univ, Fintype.card_fin] at total
  change 2 < (Finset.univ.filter p).card
  omega

/-- Invalid triples map to a sentinel outside the bounded word space.
Different orderings can supply the same word. Image removes duplicates. -/
def trial (r : Band) (t : Fin 8 × Fin 8 × Fin 8) : ℕ :=
  let (i,j,k) := t
  if h : i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      (localRow l b r i).isSome ∧ (localRow l b r j).isSome ∧ (localRow l b r k).isSome then
    decodeThree l b (fun a => (localRow l b r a).getD 0) i j k h.1 h.2.1 h.2.2.1
  else 2 ^ 63

def viable (r : Band) : Finset ℕ :=
  (Finset.univ.image (trial l b r)).filter fun x => x < 2 ^ 63 ∧ distance (send l b x) r ≤ 23

theorem mem_viable (r : Band) (x : ℕ) :
    x ∈ viable l b r ↔ x < 2 ^ 63 ∧ distance (send l b x) r ≤ 23 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := Finset.two_lt_card_iff.mp (three_correct l b h.2)
  have ei := (Finset.mem_filter.mp hi).2
  have ej := (Finset.mem_filter.mp hj).2
  have ek := (Finset.mem_filter.mp hk).2
  refine Finset.mem_image.mpr ⟨(i,j,k), Finset.mem_univ _, ?_⟩
  simp only [trial]
  split
  · exact decodeThree_eq l b _ _ _ _ _ _ _ h.1 (by simp [ei, ej, ek])
  · rename_i bad
    exact False.elim (bad (by simp [ij, ik, jk, ei, ej, ek]))

def receive (r : Band) : Option ℕ :=
  if (viable l b r).Nonempty then some (∑ x ∈ viable l b r, x) else none

theorem receive_correct {x : ℕ} (hx : x < 2 ^ 63) {r : Band}
    (hd : distance (send l b x) r ≤ 23) : receive l b r = some x := by
  have eq : viable l b r = {x} := by
    ext y
    rw [mem_viable, Finset.mem_singleton]
    exact ⟨fun h => unique_word_bits l b h.1 hx r (by omega), by rintro rfl; exact ⟨hx, hd⟩⟩
  simp [receive, eq]

theorem reject_24 {x : ℕ} (hx : x < 2 ^ 63) {r : Band}
    (hd : distance (send l b x) r = 24) : receive l b r = none := by
  have empty : ¬(viable l b r).Nonempty := by
    rintro ⟨y,hy⟩
    obtain ⟨h₁, h₂⟩ := (mem_viable l b r y).mp hy
    have he := unique_word_bits l b h₁ hx r (by rw [hd]; omega)
    subst y
    omega
  simp [receive, empty]

/-- Protect both positions and the three orders on each position. -/
def transmit (x : History) (t : Bool) (o : Fin 3) : Band :=
  send l o (rolling l (window x t) o)

/-- Accept only after every band has a bounded-distance candidate. -/
def readFive (r : Bool → Fin 3 → Band) : Option (Fin 5 → ℕ) :=
  let d := fun t o => receive l o (r t o)
  if ∀ t o, (d t o).isSome then
    some (recoverFive l (fun t o => residues l o ((d t o).getD 0)))
  else none

theorem readFive_correct (x : History) (r : Bool → Fin 3 → Band)
    (h : ∀ t o, distance (transmit l x t o) (r t o) ≤ 23) :
    readFive l r = some (fun i => (x i).val) := by
  have e (t : Bool) (o : Fin 3) :
      receive l o (r t o) = some (rolling l (window x t) o) :=
    receive_correct l o (rolling_lt l _ _) (h t o)
  simp [readFive, e]
  exact recoverFive_eq l x

end InfoGeometry.LLM.Engram.V41.Protected
