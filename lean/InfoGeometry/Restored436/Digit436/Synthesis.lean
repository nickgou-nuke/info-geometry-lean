/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.WordClifford
public import InfoGeometry.Restored436.Digit436.PointCount
public import InfoGeometry.Restored436.Digit436.CantorLattice
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

/-!
# A finite-field point count that does not descend to the Clifford quotient

The address labels a genuine Cantor endpoint, a basis word and an integer
matrix. Each integer address is used as the determinant of its own matrix.
The kernel size over the field of three elements distinguishes two addresses
even when their Clifford images agree.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Arithmetic.Synthesis

open CantorLattice PointCount
open InfoGeometry.Algebra

/-- Decode a lattice point by the unique binary word that produced it. -/
def latticeEquiv (n : ℕ) : Word n ≃ ↥(stage n) :=
  Equiv.ofBijective (fun w => ⟨code n w, Finset.mem_image.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => code_injective n (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨w, rfl⟩⟩

/-- Read the same binary address as a doubled word in the tensor algebra. -/
def tensorEquiv (n : ℕ) : Word n ≃ ↥(WordClifford.stage n) :=
  Equiv.ofBijective
    (fun w => ⟨WordClifford.address n w, Finset.mem_map.mpr ⟨w, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => (WordClifford.address n).injective (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨w, rfl⟩⟩

def latticeToTensor (n : ℕ) : ↥(stage n) ≃ ↥(WordClifford.stage n) :=
  (latticeEquiv n).symm.trans (tensorEquiv n)

theorem preserves_address (n : ℕ) (w : Word n) :
    (latticeToTensor n (latticeEquiv n w)).val = WordClifford.address n w := by
  rw [latticeToTensor, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Removing the single Clifford image from the finite class measures
the linear nullity precisely on the span of this independent family. -/
theorem virtual_loss (n : ℕ) :
    count (finiteClass ↥(stage n) - finiteClass Unit) =
      (Module.finrank ℚ (LinearMap.ker (WordClifford.restricted n)) : ℤ) := by
  rw [finiteClass_congr (latticeToTensor n), map_sub, count_finiteClass, count_finiteClass,
    Fintype.card_coe, WordClifford.stage_card, Fintype.card_unit,
    WordClifford.restricted_nullity, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]

theorem local_count {n : ℕ} (w : Word (n + 1)) :
    Fintype.card (Fiber 3 (code (n + 1) w)) = if w 0 then 1 else 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [kernel_count, CantorLattice.code]
  split_ifs <;> omega

/-- All pairs of a lattice address and a kernel vector in its own fiber. -/
abbrev Total (n : ℕ) := Σ x : ↥(stage n), Fiber 3 x.val

theorem total_count (n : ℕ) : Fintype.card (Total (n + 1)) = 2 ^ (n + 2) := by
  let e : Bool × Word n ≃ ↥(stage (n + 1)) :=
    (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).trans (latticeEquiv (n + 1))
  rw [Fintype.card_sigma]
  calc
    _ = ∑ p : Bool × Word n, (if p.1 then 1 else 3 : ℕ) := by
      symm
      refine Fintype.sum_equiv e _ _ ?_
      rintro ⟨b, w⟩
      change (if b then 1 else 3 : ℕ) = Fintype.card (Fiber 3 (code (n + 1) (Fin.cons b w)))
      rw [local_count, Fin.cons_zero]
    _ = _ := by
      simp [Fintype.sum_prod_type, Word, pow_succ]
      ring

/-- Virtual excess after subtracting one zero section over the whole base. -/
theorem total_excess (n : ℕ) :
    count (finiteClass (Total (n + 1)) - finiteClass ↥(stage (n + 1))) = (2 : ℤ) ^ (n + 1) := by
  rw [map_sub, count_finiteClass, count_finiteClass, total_count, Fintype.card_coe, stage_card]
  push_cast
  ring

/-- Even an arbitrary set function on Clifford elements cannot recover the count. -/
theorem no_clifford_readout (n : ℕ) :
    ¬ ∃ f : CliffordAlgebra WordClifford.bitForm → ℕ, ∀ w : Word (n + 1),
      f (WordClifford.project WordClifford.bitForm (WordClifford.address (n + 1) w)) =
        Fintype.card (Fiber 3 (code (n + 1) w)) := by
  rintro ⟨f, h⟩
  have h₀ := h (fun _ => false)
  have h₁ := h (fun _ => true)
  simp only [WordClifford.project_address, local_count] at h₀ h₁
  have hbad := h₀.symm.trans h₁
  simp at hbad

end InfoGeometry.Arithmetic.Synthesis
