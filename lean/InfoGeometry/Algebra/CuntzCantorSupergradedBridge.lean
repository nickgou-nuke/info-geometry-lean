import InfoGeometry.Algebra.CuntzSupergradedSUSY
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.CantorCuntzBasis

/-!
# Cuntz-Cantor supergraded bridge

This module connects the finite wallpaper/SUSY matrix shadow and the `O_n`
Cuntz supergraded algebra (`CuntzSupergradedSUSY`) to the binary Cuntz--Cantor
word recursion (`CantorCuntzBasis`):

* one-bit Cuntz/Cantor branch words carry odd `ZMod 2` length parity, two-bit
  words carry even parity, and word parity is additive under concatenation and
  invariant under word reversal;
* parity mismatch (`wordParityZ2 u ≠ wordParityZ2 v`) forces distinct Cuntz
  Cantor words, yielding orthogonality of odd vs. even Cuntz orbit states in
  `CantorCuntzBasis`;
* `cuntz_odd_odd_generates_even_translation_packet` pairs odd-odd even-word
  composition directly with the finite SUSY anticommutator `{Q, Q} = 2 • P_x`
  and the `O_n` Majorana anticommutator `superAnticommutator (cuntzMajoranaSupercharge n i) ...`.
-/

noncomputable section

namespace InfoGeometry.Algebra.CuntzCantorSupergradedBridge

open InfoGeometry.Canonical.CantorCuntzBasis
open InfoGeometry.Algebra.SupergradedSUSY

/-- Binary Cuntz/Cantor word parity, read in `ZMod 2`. -/
def wordParityZ2 (w : BinaryWord) : ZMod 2 :=
  (w.length : ZMod 2)

/-- A single Cuntz branch step. -/
def oddStep (b : Bool) : BinaryWord :=
  [b]

/-- A two-step Cuntz branch word. -/
def evenTwoStep (a b : Bool) : BinaryWord :=
  [a, b]

/-- The empty Cuntz word has even parity `0`. -/
theorem wordParityZ2_nil : wordParityZ2 ([] : BinaryWord) = 0 := by
  simp [wordParityZ2]

/-- Prepending a Cuntz branch bit shifts word parity by `1` in `ZMod 2`. -/
theorem wordParityZ2_cons (b : Bool) (w : BinaryWord) :
    wordParityZ2 (b :: w) = 1 + wordParityZ2 w := by
  simp [wordParityZ2, Nat.cast_add, add_comm]

/-- Reversing a Cuntz branch word preserves its `ZMod 2` parity. -/
theorem wordParityZ2_reverse (w : BinaryWord) :
    wordParityZ2 w.reverse = wordParityZ2 w := by
  simp [wordParityZ2, List.length_reverse]

/-- A one-bit Cuntz branch word is odd. -/
theorem oddStep_parity (b : Bool) :
    wordParityZ2 (oddStep b) = 1 := by
  simp [wordParityZ2, oddStep]

/-- A two-bit Cuntz branch word is even. -/
theorem evenTwoStep_parity (a b : Bool) :
    wordParityZ2 (evenTwoStep a b) = 0 := by
  change (2 : ZMod 2) = 0
  decide

/-- Word parity is additive under concatenation. -/
theorem wordParityZ2_append (u v : BinaryWord) :
    wordParityZ2 (u ++ v) = wordParityZ2 u + wordParityZ2 v := by
  simp [wordParityZ2, List.length_append, Nat.cast_add]

/-- Two odd one-bit Cuntz steps compose to an even two-bit word. -/
theorem odd_odd_concat_even (a b : Bool) :
    wordParityZ2 (oddStep a ++ oddStep b) = 0 := by
  change (2 : ZMod 2) = 0
  decide

/-- Concatenating words of equal parity always yields an even word. -/
theorem wordParityZ2_append_eq_zero_of_eq {u v : BinaryWord}
    (h : wordParityZ2 u = wordParityZ2 v) :
    wordParityZ2 (u ++ v) = 0 := by
  rw [wordParityZ2_append, h, CharTwo.add_self_eq_zero]

/-- Any odd-parity word and even-parity word are distinct in `BinaryWord`. -/
theorem ne_of_wordParityZ2_ne {u v : BinaryWord}
    (h : wordParityZ2 u ≠ wordParityZ2 v) :
    u ≠ v := by
  intro heq
  apply h
  rw [heq]

/-- Words of distinct `ZMod 2` parity represent orthogonal vectors in any Cuntz
Hilbert-basis orbit `orbitHilbert b`. -/
theorem orbit_orthogonal_of_parity_ne
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (b : HilbertBasis (List Bool) ℂ E) {u v : BinaryWord}
    (h : wordParityZ2 u ≠ wordParityZ2 v) :
    @inner ℂ E _ (InfoGeometry.Canonical.orbitHilbert b u)
      (InfoGeometry.Canonical.orbitHilbert b v) = 0 :=
  InfoGeometry.Canonical.orbit_orthogonal_of_distinct_words b
    (ne_of_wordParityZ2_ne h)

/-- Combined odd-odd Cuntz even-sector composition and SUSY translation generation
on both the finite wallpaper matrix shadow and the `O_n` Cuntz Majorana algebra. -/
theorem cuntz_odd_odd_generates_even_translation_packet
    (a b : Bool) (n : ℕ) (i : Fin n) :
    wordParityZ2 (oddStep a ++ oddStep b) = 0 ∧
      superAnticommutator Q Q = (2 : ℝ) • P_x ∧
      algebraicAnticommutator (cuntzMajoranaSupercharge n i) (cuntzMajoranaSupercharge n i) =
        (2 : ℂ) • cuntzSuperMomentum n i :=
  ⟨odd_odd_concat_even a b,
    susy_anticommutator_generates_two_smul_momentum,
    cuntz_anticommutator_generates_momentum n i⟩

end InfoGeometry.Algebra.CuntzCantorSupergradedBridge

end noncomputable section
