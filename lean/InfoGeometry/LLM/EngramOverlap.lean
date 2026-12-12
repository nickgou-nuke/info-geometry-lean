/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.EngramResidueCode

/-!
# Two adjacent observations of the V4.1 address stream

All five inputs are valid compressed IDs in a single uninterrupted stream.
The decoder uses three coordinates of each of five bands. The remaining
four-gram at the later position supplies a consistency check.
-/

namespace InfoGeometry.LLM.Engram.V41

abbrev Token := Fin 99092
abbrev History := Fin 5 → Token
abbrev Observation := Bool → Fin 3 → Fin 8 → ℕ

/-- Samples before oddification, in order from the current position backwards. -/
def taps (l : Bool) : Fin 4 → ℕ :=
  if l then ![33858405369630, 25755403400457, 15460673601360, 41309613242795]
  else ![38316048023122, 2419938046656, 17979836159674, 36993668729195]

variable (l : Bool)

theorem tap_bound (i : Fin 4) : taps l i < max 1 ((2 ^ 63 - 1) / 99092 / 2) := by
  cases l <;> fin_cases i <;> decide

/-- The pad field is unused on the full windows below. -/
def mixer : Mixer Token := Mixer.sampled Fin.val 0 (fun i => taps l i.castSucc)

def fourth : ℕ := 2 * taps l 3 + 1

theorem fits : (mixer l).Fits :=
  Mixer.sampled_fits _ _ _ 99092 (fun t => t.isLt) (by decide)
    (fun i => tap_bound l i.castSucc)

/-- The first two bands reuse the demo's causal mixer. -/
def rolling (xs : List Token) : Fin 3 → ℕ :=
  ![(mixer l).word xs false, (mixer l).word xs true,
    (mixer l).word xs true ^^^ ((mixer l).digit xs 3 * fourth l)]

theorem rolling_lt (xs : List Token) (b : Fin 3) : rolling l xs b < 2 ^ 63 := by
  have h := (mixer l).word_lt (fits l) xs
  have h₄ : (mixer l).digit xs 3 * fourth l < 2 ^ 63 :=
    Mixer.product_lt (xs.reverse[3]?.getD (mixer l).pad).isLt (by decide) (tap_bound l 3)
  fin_cases b
  · exact h false
  · exact h true
  · exact Nat.xor_lt_two_pow (h true) h₄

/-- History index 0 is newest. Lists entering the mixer are chronological. -/
def window (x : History) (now : Bool) : List Token :=
  if now then [x 3, x 2, x 1, x 0] else [x 4, x 3, x 2, x 1]

def trace5 (x : History) : Observation :=
  fun now b => residues l b (rolling l (window x now) b)

def readBand (a : Observation) (now : Bool) (b : Fin 3) : ℕ :=
  decodeThree l b (a now b) 0 1 2 (by decide) (by decide) (by decide)

theorem readBand_eq (x : History) (now : Bool) (b : Fin 3) :
    readBand l (trace5 l x) now b = rolling l (window x now) b :=
  decodeThree_eq l b _ 0 1 2 (by decide) (by decide) (by decide)
    (rolling_lt l _ _) (fun _ _ => rfl)

/-- Invert the overlap. Each coordinate of the output is an integer, so the
inverse also has a value on observations outside the image. -/
def recoverFive (a : Observation) : Fin 5 → ℕ :=
  let u := readBand l a false 0
  let v := readBand l a false 1
  let w := readBand l a false 2
  let p := readBand l a true 0
  let q := readBand l a true 1
  let middle := (p ^^^ q) / (mixer l).old
  let prev := (u ^^^ (middle * (mixer l).prev)) / (mixer l).now
  ![(p ^^^ (prev * (mixer l).prev)) / (mixer l).now,
    prev, middle, (u ^^^ v) / (mixer l).old, (v ^^^ w) / fourth l]

theorem recoverFive_eq (x : History) :
    recoverFive l (trace5 l x) = fun i => (x i).val := by
  have ho : 0 < (mixer l).old := by cases l <;> decide
  have hn : 0 < (mixer l).now := by cases l <;> decide
  have hf : 0 < fourth l := by cases l <;> decide
  have hd (a b c d : Token) :
      (mixer l).digit [d,c,b,a] 0 = a.val ∧ (mixer l).digit [d,c,b,a] 1 = b.val ∧
      (mixer l).digit [d,c,b,a] 2 = c.val ∧ (mixer l).digit [d,c,b,a] 3 = d.val :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp [recoverFive, readBand_eq, rolling, window, Mixer.word, Mixer.pairMix, hd,
    xor_cancel_left, xor_cancel_right, Nat.mul_div_cancel _ ho, Nat.mul_div_cancel _ hn,
    Nat.mul_div_cancel _ hf]
  funext i
  fin_cases i <;> rfl

theorem trace5_injective : Function.Injective (trace5 l) := by
  intro x y h
  have e := congrArg (recoverFive l) h
  rw [recoverFive_eq, recoverFive_eq] at e
  exact funext fun i => Fin.ext (congrFun e i)

/-- Either individual observation misses an endpoint of the five-ID history. -/
theorem single_position_loses (t : Bool) :
    ¬ Function.Injective (fun x : History => trace5 l x t) := by
  intro h
  cases t
  · have e := h (a₁ := ![0,0,0,0,0]) (a₂ := ![1,0,0,0,0]) rfl
    exact (by decide : (0 : Token) ≠ 1) (congrFun e 0)
  · have e := h (a₁ := ![0,0,0,0,0]) (a₂ := ![0,0,0,0,1]) rfl
    exact (by decide : (0 : Token) ≠ 1) (congrFun e 4)

theorem joint_fiber (x : History) :
    (⋂ t, {y | trace5 l y t = trace5 l x t}) = ({x} : Set History) :=
  (joint_iff_singleton (fun t y => trace5 l y t)).mp (trace5_injective l) x

/-- Erasure and error budgets are per position and order. No distributional
assumption is needed, even when different bands lose different heads. -/
theorem robust_trace {x y : History} (r : Observation)
    (E A B : Bool → Fin 3 → Finset (Fin 8))
    (budget : ∀ t b, (E t b).card + (A t b).card + (B t b).card < 6)
    (ha : ∀ t b i, i ∉ E t b → i ∉ A t b → trace5 l x t b i = r t b i)
    (hb : ∀ t b i, i ∉ E t b → i ∉ B t b → trace5 l y t b i = r t b i) : x = y := by
  apply trace5_injective l
  funext t b
  exact congrArg (residues l b) (unique_word l b (rolling_lt l (window x t) b)
    (rolling_lt l (window y t) b) (r t b) (E t b) (A t b) (B t b) (budget t b)
    (ha t b) (hb t b))

/-- Only fifteen specified coordinates of the trace need to be correct. -/
theorem fifteen_suffice (x : History) (a : Observation)
    (good : ∀ t b, (t = false ∨ b ≠ 2) → ∀ i ∈ ([0,1,2] : List (Fin 8)),
      a t b i = trace5 l x t b i) :
    recoverFive l a = fun i => (x i).val := by
  have e (t : Bool) (b : Fin 3) (h : t = false ∨ b ≠ 2) :
      readBand l a t b = readBand l (trace5 l x) t b := by
    rw [readBand_eq]
    exact decodeThree_eq l b _ 0 1 2 (by decide) (by decide) (by decide)
      (rolling_lt l _ _) (good t b h)
  rw [← recoverFive_eq l x]
  simp only [recoverFive, e false 0 (by decide), e false 1 (by decide),
    e false 2 (by decide), e true 0 (by decide), e true 1 (by decide)]

/-- The exact obstruction on raw histories is the tokenizer quotient.
The decoder in this statement is arbitrary, with no model class restriction. -/
theorem raw_target_iff {R A : Type*} [Nonempty A] (code : R → Token)
    (g : (Fin 5 → R) → A) :
    (∃ d : Observation → A, g = d ∘ (fun x => trace5 l (code ∘ x))) ↔
      ∀ x y, code ∘ x = code ∘ y → g x = g y := by
  rw [target_decoder_iff (fun t (x : Fin 5 → R) => trace5 l (code ∘ x) t) g]
  exact ⟨fun h x y he => h x y (fun t => congrFun (congrArg (trace5 l) he) t),
    fun h x y he => h x y (trace5_injective l (funext he))⟩

/-- Even all eight four-gram heads alone cannot separate four compressed IDs.
They factor through one 63-bit word. This concerns a single order. -/
theorem fourgram_alone_loses :
    ¬ Function.Injective (fun x : Fin 4 → Token =>
      residues l 2 (rolling l [x 3, x 2, x 1, x 0] 2)) := by
  intro h
  let f : (Fin 4 → Token) → Fin (2 ^ 63) := fun x =>
    ⟨rolling l [x 3, x 2, x 1, x 0] 2, rolling_lt l _ _⟩
  have hi : Function.Injective f := fun _ _ e =>
    h (congrArg (fun z : Fin (2 ^ 63) => residues l 2 z.val) e)
  have hc := Fintype.card_le_of_injective f hi
  simp only [Token, Fintype.card_fun, Fintype.card_fin] at hc
  exact (by decide : ¬ 99092 ^ 4 ≤ 2 ^ 63) hc

open InfoGeometry.Routing.ProofNGram

/-- PR 523. With five preceding actions encoded as compressed IDs, the
two-read table has exactly the same sharp recall budget as the explicit
history. Distinct continuations of one history still consume separate slots. -/
theorem proof_budget_iff {R A : Type*} [DecidableEq A] (rows : Finset R)
    (hist : R → History) (label : R → A) (k : ℕ) :
    (∃ table : Observation → Finset A, (∀ q, (table q).card ≤ k) ∧
      ∀ r ∈ rows, label r ∈ table (trace5 l (hist r))) ↔
      ∀ x, (support rows hist label x).card ≤ k := by
  rw [← budget_iff]
  constructor
  · rintro ⟨table, bound, hit⟩
    exact ⟨table ∘ trace5 l, fun x => bound (trace5 l x), hit⟩
  · rintro ⟨table, bound, hit⟩
    refine ⟨table ∘ Function.invFun (trace5 l), fun q => bound _, ?_⟩
    intro r hr
    rw [Function.comp_apply, Function.leftInverse_invFun (trace5_injective l) (hist r)]
    exact hit r hr

end InfoGeometry.LLM.Engram.V41
