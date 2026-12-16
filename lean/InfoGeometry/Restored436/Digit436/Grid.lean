/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.CantorLattice
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# All triadic grid points in the Cantor set

A left endpoint has even numerator. Its right endpoint has odd numerator.
Self-similarity proves that these exhaust the grid at every depth.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.CantorLattice

theorem one_mem : (1 : ℝ) ∈ cantorSet := by
  refine Set.mem_iInter.mpr ?_
  intro n
  induction n with
  | zero => simp
  | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩

theorem even_code (n : ℕ) (w : Word n) : 2 ∣ code n w := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (fun i => w i.succ)
    rw [code]
    split <;> omega

/-- Append the most significant allowed digit. -/
theorem high_digit {n x : ℕ} (hx : x ∈ stage n) (b : Bool) :
    x + 3 ^ n * (if b then 2 else 0) ∈ stage (n + 1) := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
  rw [Nat.add_comm n 1]
  refine Finset.mem_image.mpr ⟨join 1 n w (fun _ => b), Finset.mem_univ _, ?_⟩
  rw [code_join]
  simp [code]

def grid (n : ℕ) : Finset ℕ := stage n ∪ (stage n).image (fun a => a + 1)

theorem grid_card (n : ℕ) : (grid n).card = 2 ^ (n + 1) := by
  have hd : Disjoint (stage n) ((stage n).image fun a => a + 1) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hx
    obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hy
    have h := even_code n w
    have h' := even_code n v
    omega
  rw [grid, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h => Nat.add_right_cancel h),
    stage_card, pow_succ, Nat.mul_two]

theorem high_grid {n x : ℕ} (hx : x ∈ grid n) (b : Bool) :
    x + 3 ^ n * (if b then 2 else 0) ∈ grid (n + 1) := by
  rcases Finset.mem_union.mp hx with h | h
  · exact Finset.mem_union.mpr (Or.inl (high_digit h b))
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨_, high_digit hy b, by omega⟩))

/-- No additional integer points lie on the rescaled Cantor set. -/
theorem mem_grid_iff (n x : ℕ) : x ∈ grid n ↔ (x : ℝ) / 3 ^ n ∈ cantorSet := by
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · exact endpoint_mem h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hy
    simpa using cylinder_mem n w one_mem
  · induction n generalizing x with
    | zero =>
      intro h
      have hx : (x : ℝ) ≤ 1 := by simpa using (cantorSet_subset_unitInterval h).2
      have hle : x ≤ 1 := by exact_mod_cast hx
      have hz : 0 ∈ stage 0 :=
        Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, rfl⟩
      rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
      · exact Finset.mem_union.mpr (Or.inl hz)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨0, hz, rfl⟩))
    | succ n ih =>
      intro h
      rw [cantorSet_eq_union_halves] at h
      have hpow : (0 : ℝ) < 3 ^ n := by positivity
      rcases h with ⟨y, hy, he⟩ | ⟨y, hy, he⟩
      · rw [pow_succ] at he
        have hxy : (x : ℝ) / 3 ^ n = y := by
          field_simp at he ⊢
          linarith
        have hx := ih x (hxy.symm ▸ hy)
        simpa using high_grid hx false
      · rw [pow_succ] at he
        field_simp at he
        have hy0 : 0 ≤ y := (cantorSet_subset_unitInterval hy).1
        have hb : (3 : ℝ) ^ n * 2 ≤ x := by
          linarith [mul_nonneg hpow.le hy0]
        have hb' : 3 ^ n * 2 ≤ x := by exact_mod_cast hb
        have hxy : ((x - 3 ^ n * 2 : ℕ) : ℝ) / 3 ^ n = y := by
          rw [Nat.cast_sub hb']
          push_cast
          field_simp
          linarith
        have hx := ih (x - 3 ^ n * 2) (hxy.symm ▸ hy)
        simpa [Nat.sub_add_cancel hb'] using high_grid hx true

/-- Cardinality of the actual grid, expressed as a subtype without an
a priori bounding box. -/
noncomputable def gridEquiv (n : ℕ) :
    {x : ℕ // (x : ℝ) / 3 ^ n ∈ cantorSet} ≃ ↥(grid n) :=
  Equiv.subtypeEquivRight (fun x => (mem_grid_iff n x).symm)

theorem lattice_point_count (n d : ℕ) :
    Nat.card (Fin d → {x : ℕ // (x : ℝ) / 3 ^ n ∈ cantorSet}) = 2 ^ ((n + 1) * d) := by
  rw [Nat.card_congr (Equiv.arrowCongr (Equiv.refl (Fin d)) (gridEquiv n)),
    Nat.card_eq_fintype_card]
  simp [grid_card, pow_mul]

end InfoGeometry.Arithmetic.CantorLattice
