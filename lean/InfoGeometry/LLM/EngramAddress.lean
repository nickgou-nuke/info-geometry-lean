/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.CausalNGramMemory
import InfoGeometry.Routing.ProofNGram
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.LawfulXor.Basic

/-!
# What the Engram demo's lookup addresses determine

For one fixed layer, false selects bigrams and true selects trigrams.
Tokens are chronological, multipliers are newest first. Each head gets
its own table, represented by tagging its row with the head. Work in the
nonnegative signed 64-bit range, with no assertion about invalid input IDs.
-/

namespace InfoGeometry.LLM.Engram
open CausalNGramMemory
open InfoGeometry.Routing.ProofNGram

abbrev Head := Bool × Fin 8

/-- The two groups of eight moduli. The first argument selects layer 1 or 15. -/
def demoPrimes : Bool → Bool → Fin 8 → ℕ
  | false, false => ![646403, 646411, 646421, 646423, 646433, 646453, 646519, 646523]
  | false, true => ![646537, 646543, 646549, 646571, 646573, 646577, 646609, 646619]
  | true, false => ![646631, 646637, 646643, 646669, 646687, 646721, 646757, 646771]
  | true, true => ![646781, 646823, 646831, 646837, 646843, 646859, 646873, 646879]

/-- Four congruences suffice whenever these moduli are pairwise coprime
and their product covers the input range. -/
def Covers (p : Fin 8 → ℕ) : Prop :=
  ([0, 1, 2, 3] : List (Fin 8)).Pairwise (fun i j => Nat.Coprime (p i) (p j)) ∧
    2 ^ 63 ≤ ([0, 1, 2, 3].map p).prod

theorem demo_covers (layer band : Bool) : Covers (demoPrimes layer band) := by
  cases layer <;> cases band <;> unfold Covers <;> decide

/-- A witness in the word domain. Attainment by the tokenizer is a separate question. -/
theorem three_insufficient (layer band : Bool) :
    let p := demoPrimes layer band
    let z := p 0 * p 1 * p 2
    0 < z ∧ z < 2 ^ 63 ∧ z % p 0 = 0 ∧ z % p 1 = 0 ∧ z % p 2 = 0 ∧ z % p 3 ≠ 0 := by
  cases layer <;> cases band <;> decide

/-- Reconstruct a word using just heads 0 through 3. -/
def recover (p : Fin 8 → ℕ) (hp : Covers p) (r : Fin 8 → ℕ) : ℕ :=
  (Nat.chineseRemainderOfList r p [0, 1, 2, 3] hp.1).val % ([0, 1, 2, 3].map p).prod

theorem recover_eq (p : Fin 8 → ℕ) (hp : Covers p) {x : ℕ} (hx : x < 2 ^ 63)
    (r : Fin 8 → ℕ) (hr : ∀ i ∈ ([0, 1, 2, 3] : List (Fin 8)), r i = x % p i) :
    recover p hp r = x := by
  have h := Nat.chineseRemainderOfList_modEq_unique r p [0, 1, 2, 3] hp.1
    (z := x) (fun i hi => by rw [hr i hi]; exact (Nat.mod_modEq _ _).symm)
  exact Eq.trans h.symm (Nat.mod_eq_of_lt (hx.trans_le hp.2))

variable {T : Type*}

/-- Arbitrary token compression, raw padding ID, then the three multipliers. -/
structure Mixer (T : Type*) where
  code : T → ℕ
  pad : T
  now : ℕ
  prev : ℕ
  old : ℕ

namespace Mixer
variable (m : Mixer T)

/-- Small alphabet for the collision and locality examples. -/
def toy : Mixer (Fin 8) := ⟨Fin.val, 0, 1, 3, 5⟩

/-- Sufficient arithmetic domain for natural-number XOR to model the demo. -/
def Fits : Prop :=
  ∀ t, m.code t * m.now < 2 ^ 63 ∧ m.code t * m.prev < 2 ^ 63 ∧ m.code t * m.old < 2 ^ 63

/-- The odd multiplier rule in the demo cannot overflow a nonnegative signed
64-bit product on a valid ID. This includes the fallback upper bound of one. -/
theorem product_lt {c v r : ℕ} (hc : c < v) (hv : v ≤ 2 ^ 63)
    (hr : r < max 1 ((2 ^ 63 - 1) / v / 2)) :
    c * (2 * r + 1) < 2 ^ 63 := by
  rcases lt_max_iff.mp hr with hr | hr
  · have hr₀ : r = 0 := by omega
    simpa [hr₀] using hc.trans_le hv
  · have hb : 2 * r + 1 ≤ (2 ^ 63 - 1) / v := by omega
    exact lt_of_le_of_lt ((Nat.mul_le_mul hc.le hb).trans (Nat.mul_div_le _ _)) (by decide)

/-- Turn three sampled nonnegative integers into the shared odd multipliers. -/
def sampled (code : T → ℕ) (pad : T) (r : Fin 3 → ℕ) : Mixer T :=
  ⟨code, pad, 2 * r 0 + 1, 2 * r 1 + 1, 2 * r 2 + 1⟩

theorem sampled_fits (code : T → ℕ) (pad : T) (r : Fin 3 → ℕ) (v : ℕ)
    (hc : ∀ t, code t < v) (hv : v ≤ 2 ^ 63)
    (hr : ∀ i, r i < max 1 ((2 ^ 63 - 1) / v / 2)) :
    (sampled code pad r).Fits := by
  intro t
  exact ⟨product_lt (hc t) hv (hr 0), product_lt (hc t) hv (hr 1),
    product_lt (hc t) hv (hr 2)⟩

theorem toy_fits : toy.Fits := by
  unfold Fits
  decide

/-- Offset zero reads the current token. Missing positions use the compressed pad. -/
def digit (xs : List T) (k : ℕ) : ℕ := m.code (xs.reverse[k]?.getD m.pad)

def pairMix (xs : List T) : ℕ := (m.digit xs 0 * m.now) ^^^ (m.digit xs 1 * m.prev)

/-- All heads of one band use the same mixed word. -/
def word (xs : List T) (band : Bool) : ℕ :=
  if band then m.pairMix xs ^^^ (m.digit xs 2 * m.old) else m.pairMix xs

theorem word_lt (hm : m.Fits) (xs : List T) (band : Bool) : m.word xs band < 2 ^ 63 := by
  have h : m.pairMix xs < 2 ^ 63 :=
    Nat.xor_lt_two_pow (hm (xs.reverse[0]?.getD m.pad)).1
      (hm (xs.reverse[1]?.getD m.pad)).2.1
  cases band
  · exact h
  · exact Nat.xor_lt_two_pow h (hm (xs.reverse[2]?.getD m.pad)).2.2

end Mixer

def width (h : Head) : ℕ := if h.1 then 3 else 2

variable (m : Mixer T) (p : Bool → Fin 8 → ℕ)

/-- Tags model disjoint embedding blocks. A local row may be reused across tokens. -/
def key (h : Head) (xs : List T) : Head × ℕ :=
  (h, m.word xs h.1 % p h.1 h.2)

theorem address_apply (xs : List T) (h : Head) :
    address width (key m p) xs h = (h, m.word xs h.1 % p h.1 h.2) := by
  obtain ⟨b, i⟩ := h
  cases b <;> simp [address, width, key, Mixer.word, Mixer.pairMix, Mixer.digit]

theorem distinct_reads (xs : List T) :
    (footprint (address width (key m p) xs)).card = 16 := by
  have hi : Function.Injective (address width (key m p) xs) := by
    intro a b he
    simpa only [address_apply] using congrArg Prod.fst he
  exact (footprint_full_iff _).mpr hi |>.trans (by simp [Head])

variable (hp : ∀ b, Covers (p b))

/-- Decode both words independently from the tagged addresses. -/
def readWord (a : Head → Head × ℕ) (b : Bool) : ℕ :=
  recover (p b) (hp b) (fun i => (a (b, i)).2)

theorem readWord_eq (hm : m.Fits) (xs : List T) (b : Bool) :
    readWord p hp (address width (key m p) xs) b = m.word xs b := by
  apply recover_eq _ _ (m.word_lt hm xs b)
  intro i _
  rw [address_apply]

/-- The exact remaining information in all sixteen addresses at a single position. -/
def signatureOf (xs : List T) : ℕ × ℕ := (m.pairMix xs, m.digit xs 2)

def unpack (a : Head → Head × ℕ) : ℕ × ℕ :=
  (readWord p hp a false, (readWord p hp a false ^^^ readWord p hp a true) / m.old)

theorem unpack_eq (hm : m.Fits) (ho : 0 < m.old) (xs : List T) :
    unpack m p hp (address width (key m p) xs) = signatureOf m xs := by
  simp only [unpack, readWord_eq m p hp hm, Mixer.word, Bool.false_eq_true,
    ↓reduceIte, xor_cancel_left, Nat.mul_div_cancel _ ho, signatureOf]

include hp in
theorem address_eq_iff (hm : m.Fits) (ho : 0 < m.old) (xs ys : List T) :
    address width (key m p) xs = address width (key m p) ys ↔
      signatureOf m xs = signatureOf m ys := by
  constructor
  · intro e
    simpa only [unpack_eq m p hp hm ho] using congrArg (unpack m p hp) e
  · intro e
    obtain ⟨e₂, e₃⟩ := Prod.mk.inj e
    funext h
    simp only [address_apply, Mixer.word, e₂, e₃]

include hp in
/-- The PR's decoder criterion, reduced to a concrete pair of integers. -/
theorem decode_iff {V W : Type*} [Nonempty W] (hm : m.Fits) (ho : 0 < m.old)
    (table : Head × ℕ → V) (ht : Function.Injective table) (target : List T → W) :
    (∃ f : (Head → V) → W, target = f ∘ (fun xs => table ∘ address width (key m p) xs)) ↔
      ∀ xs ys, signatureOf m xs = signatureOf m ys → target xs = target ys := by
  rw [decode_iff_constant_on_collisions _ _ _ ht]
  simp only [address_eq_iff m p hp hm ho]

include hp in
/-- The same row identifiers match, preserving multiplicities for any empirical ranking. -/
theorem matching_rows {R : Type*} (hm : m.Fits) (ho : 0 < m.old)
    (rows : Finset R) (hist : R → List T) (xs : List T) :
    rows.filter (fun r => address width (key m p) (hist r) = address width (key m p) xs) =
      rows.filter (fun r => signatureOf m (hist r) = signatureOf m xs) := by
  ext r
  simp only [Finset.mem_filter, address_eq_iff m p hp hm ho]

include hp in
theorem support_eq {R A : Type*} [DecidableEq A] (hm : m.Fits) (ho : 0 < m.old)
    (rows : Finset R) (hist : R → List T) (act : R → A) (xs : List T) :
    support rows (address width (key m p) ∘ hist) act (address width (key m p) xs) =
      support rows (signatureOf m ∘ hist) act (signatureOf m xs) := by
  exact congrArg (Finset.image act) (matching_rows m p hp hm ho rows hist xs)

/-- Two successive address tuples recover four compressed IDs, newest first.
The older tuple supplies the pair needed to resolve the newer pair. -/
def readFour (before after : Head → Head × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let u := unpack m p hp before
  let v := unpack m p hp after
  let prev := (u.1 ^^^ (v.2 * m.prev)) / m.now
  ((v.1 ^^^ (prev * m.prev)) / m.now, prev, v.2, u.2)

theorem readFour_eq (hm : m.Fits) (ho : 0 < m.old) (hn : 0 < m.now)
    (xs : List T) (t : T) :
    readFour m p hp (address width (key m p) xs) (address width (key m p) (xs ++ [t])) =
      (m.code t, m.digit xs 0, m.digit xs 1, m.digit xs 2) := by
  have d (i : ℕ) : m.digit (xs ++ [t]) (i + 1) = m.digit xs i := by
    simp [Mixer.digit]
  have d₀ : m.digit (xs ++ [t]) 0 = m.code t := by simp [Mixer.digit]
  simp only [readFour, unpack_eq m p hp hm ho, signatureOf, Mixer.pairMix,
    d 1, d 0, d₀, xor_cancel_right, Nat.mul_div_cancel _ hn]

/-- The action at the decision point is held out of the lookup.
This lookup uses the history component of the PR's proof key before scoring. -/
theorem before_action {G : Type*} (g : G) (past future : List T) :
    address width (key m p) (keyAt 3 past.length g (past ++ future)).2 =
      address width (key m p) past := by
  funext h
  have hw : width h ≤ 3 := by unfold width; split <;> decide
  change key m p h (suffix (width h) (suffix 3 ((past ++ future).take past.length))) =
    key m p h (suffix (width h) past)
  rw [suffix_nested hw, List.take_append_length]

end InfoGeometry.LLM.Engram
