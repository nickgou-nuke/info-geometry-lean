/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Prod

@[expose] public section

/-!
# Counting labels when one digit is masked

For every positive modulus q, let u range over the q^m possible low parts,
and let v and b range independently over ZMod q. We count distinct labels
in the one-digit example in §2 of *The extended Riemann hypothesis for
Dedekind zeta functions* (OpenAI, 11 December 2026). The count is a finite
image cardinality. No analytic estimates or primality hypotheses are needed.
-/

namespace InfoGeometry.Arithmetic.Mask

/-- The low part and one extra digit. -/
abbrev Digits (q m : ℕ) := Fin (q ^ m) × ZMod q

/-- Each row also includes an independently varying mask. -/
abbrev Row (q m : ℕ) := Digits q m × ZMod q

variable {q m : ℕ}

/-- Exact integer signal, with the least nonnegative representative of v. -/
def signal (x : Digits q m) : ℕ := x.1.val + q ^ m * x.2.val

/-- Report the low part u and the digit v itself. -/
def clear (r : Row q m) : Digits q m := r.1

/-- Report the low part u and the residue v - b. -/
def masked (r : Row q m) : Digits q m := (r.1.1, r.1.2 - r.2)

/-- Append y to a given pair of labels, retaining the exact integer value. -/
def appendSignal (f : Row q m → Digits q m) (r : Row q m) : Digits q m × ℕ :=
  (f r, signal r.1)

theorem clear_surjective : Function.Surjective (clear (q := q) (m := m)) :=
  fun x => ⟨(x, 0), rfl⟩

theorem masked_surjective : Function.Surjective (masked (q := q) (m := m)) := by
  rintro ⟨u, v⟩
  exact ⟨((u, v), 0), by simp [masked]⟩

variable [NeZero q]

/-- The number of different column labels as the row varies. -/
def labelCount {α : Type*} [DecidableEq α] (f : Row q m → α) : ℕ :=
  (Finset.univ.image f).card

theorem low_count (q m : ℕ) [NeZero q] :
    labelCount (fun r : Row q m => r.1.1) = q ^ m := by
  have h : Function.Surjective (fun r : Row q m => r.1.1) :=
    fun u => ⟨((u, 0), 0), rfl⟩
  rw [labelCount, Finset.image_univ_of_surjective h, Finset.card_univ, Fintype.card_fin]

theorem pair_count (f : Row q m → Digits q m) (h : Function.Surjective f) :
    labelCount f = q ^ (m + 1) := by
  rw [labelCount, Finset.image_univ_of_surjective h, Finset.card_univ]
  simp only [Digits, Fintype.card_prod, Fintype.card_fin, ZMod.card, pow_succ]

/-- Both readings have exactly the same number of possible pairs. -/
theorem before_counts (q m : ℕ) [NeZero q] :
    labelCount (clear (q := q) (m := m)) = q ^ (m + 1) ∧
    labelCount (masked (q := q) (m := m)) = q ^ (m + 1) :=
  ⟨pair_count _ clear_surjective, pair_count _ masked_surjective⟩

/-- For the clear reading y is determined by the pair already present. -/
theorem clear_count (q m : ℕ) [NeZero q] :
    labelCount (appendSignal (clear (q := q) (m := m))) = q ^ (m + 1) := by
  let g : Digits q m → Digits q m × ℕ := fun x => (x, signal x)
  have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst h
  change (Finset.univ.image (g ∘ (clear (q := q) (m := m)))).card = _
  rw [Finset.image_comp, Finset.card_image_of_injective _ hg]
  exact pair_count _ clear_surjective

/-- Knowing u and y recovers v by cancellation. The residue then recovers b. -/
theorem masked_injective :
    Function.Injective (appendSignal (masked (q := q) (m := m))) := by
  rintro ⟨⟨u, v⟩, b⟩ ⟨⟨u', v'⟩, b'⟩ h
  simp only [appendSignal, masked, signal, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, hc⟩, hy⟩ := h
  have hv : v = v' := ZMod.val_injective q
    (Nat.mul_left_cancel (Nat.pow_pos (NeZero.pos q)) (Nat.add_left_cancel hy))
  subst v'
  have hb : b = b' := sub_right_inj.mp hc
  subst b'
  rfl

/-- For the masked reading, appending y distinguishes every row. -/
theorem masked_count (q m : ℕ) [NeZero q] :
    labelCount (appendSignal (masked (q := q) (m := m))) = q ^ (m + 2) := by
  rw [labelCount, Finset.card_image_of_injective _ masked_injective, Finset.card_univ]
  simp only [Row, Digits, Fintype.card_prod, Fintype.card_fin, ZMod.card, pow_succ]

/-- Appending the same exact signal gives a factor of q between the two counts. -/
theorem gain_factor (q m : ℕ) [NeZero q] :
    labelCount (appendSignal (masked (q := q) (m := m))) =
      labelCount (appendSignal (clear (q := q) (m := m))) * q := by
  rw [masked_count, clear_count, pow_succ q (m + 1)]

end InfoGeometry.Arithmetic.Mask
