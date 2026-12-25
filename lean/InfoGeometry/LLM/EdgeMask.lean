/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

@[expose] public section

/-!
# What can a binary attention mask express?

The domain D specifies the hard candidates, for example all permutations.
The readout of one candidate chooses one column per row. The canonical mask
contains the edges that occur in at least one accepted candidate.
-/

namespace InfoGeometry.BalancedAttention.EdgeMask

universe u v w

variable {D : Type u} {I : Type v} {J : Type w} (readout : D → I → J) (allowed : D → Prop)

/-- Existence of a legal source for a single edge. -/
def used (i : I) (j : J) : Prop :=
  ∃ d, allowed d ∧ readout d i = j

/-- This mask accepts exactly the intended candidates. -/
def exactOn (mask : I → J → Prop) : Prop :=
  ∀ d, allowed d ↔ ∀ i, mask i (readout d i)

/-- Every mask accepting all legal candidates contains every used edge. -/
theorem least {mask : I → J → Prop}
    (h : ∀ d, allowed d → ∀ i, mask i (readout d i)) (i : I) (j : J)
    (he : used readout allowed i j) : mask i j := by
  obtain ⟨d, hd, rfl⟩ := he
  exact h d hd i

/-- A mask exists exactly when recombining independently legal edges
cannot produce a forbidden candidate inside the given domain. -/
theorem exists_exact_iff :
    (∃ mask, exactOn readout allowed mask) ↔
      ∀ d, (∀ i, used readout allowed i (readout d i)) → allowed d := by
  constructor
  · rintro ⟨mask, h⟩ d hd
    exact (h d).mpr fun i => least readout allowed (fun x => (h x).mp) i _ (hd i)
  · intro h
    exact ⟨used readout allowed, fun d => ⟨fun hd _ => ⟨d, hd, rfl⟩, h d⟩⟩

/-- A single excluded recombination is a certificate against every mask. -/
theorem excluded_obstruction (d : D) (hd : ¬ allowed d)
    (h : ∀ i, used readout allowed i (readout d i)) :
    ¬ ∃ mask, exactOn readout allowed mask :=
  fun hm => hd ((exists_exact_iff readout allowed).mp hm d h)

/-- Cyclic shifts use every edge of the three by three table. -/
theorem cyclic_coverage : ∀ i j : Fin 3, ∃ d : Fin 3, i + d = j := by decide

/-- The transposition (01), written without a choice of a permutation library. -/
def swap01 (i : Fin 3) : Fin 3 := if i = 0 then 1 else if i = 1 then 0 else 2

theorem swap01_involutive : ∀ i : Fin 3, swap01 (swap01 i) = i := by decide

theorem swap01_excluded : ¬ ∃ d : Fin 3, ∀ i : Fin 3, swap01 i = i + d := by decide

/-- This statement only tests a mask on four bijections. Three are cyclic
shifts and the fourth is an involutive transposition. -/
theorem cyclic_obstruction (mask : Fin 3 → Fin 3 → Prop)
    (h : ∀ d i : Fin 3, mask i (i + d)) :
    (∀ i, mask i (swap01 i)) ∧ ¬ ∃ d : Fin 3, ∀ i : Fin 3, swap01 i = i + d := by
  refine ⟨?_, swap01_excluded⟩
  intro i
  obtain ⟨d, hd⟩ := cyclic_coverage i (swap01 i)
  exact hd ▸ h d i

/-- Numerators of the positive counterexample with denominator twelve. -/
def numerator (i j : Fin 3) : Nat := if swap01 i = j then 10 else 1

theorem margins_twelve :
    (∀ i j, 0 < numerator i j) ∧
    (∀ i, numerator i 0 + numerator i 1 + numerator i 2 = 12) ∧
    (∀ j, numerator 0 j + numerator 1 j + numerator 2 j = 12) := by decide

/-- The same diagonal obstruction works over any encoding separating
the two weights. In the real problem the encoding is division by 12. -/
theorem no_cyclic_weights {α : Type} (encode : Nat → α) (h : encode 1 ≠ encode 10) :
    ¬ ∃ w : Fin 3 → α, ∀ i j : Fin 3, encode (numerator i j) = w (j - i) := by
  rintro ⟨w, hw⟩
  have h0 : encode 1 = w 0 := hw 0 0
  have h2 : encode 10 = w 0 := hw 2 2
  exact h (h0.trans h2.symm)

end InfoGeometry.BalancedAttention.EdgeMask
