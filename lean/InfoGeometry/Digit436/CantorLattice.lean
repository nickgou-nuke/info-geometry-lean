/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Topology.Instances.CantorSet
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Exact integer addresses of the middle-thirds set

Index zero holds the least significant digit. Dividing by the depth scale
gives left endpoints. Reduction modulo a smaller power of three therefore
keeps a suffix of the usual geometric address.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.CantorLattice

abbrev Word (n : ℕ) := Fin n → Bool

def code : (n : ℕ) → Word n → ℕ
  | 0, _ => 0
  | n + 1, w => 3 * code n (fun i => w i.succ) + if w 0 then 2 else 0

theorem code_lt (n : ℕ) (w : Word n) : code n w < 3 ^ n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    have h := ih (fun i => w i.succ)
    rw [code, pow_succ]
    split <;> omega

theorem code_injective (n : ℕ) : Function.Injective (code n) := by
  induction n with
  | zero => exact fun a b _ => Subsingleton.elim a b
  | succ n ih =>
    intro a b h
    rw [code, code] at h
    have ht : code n (fun i => a i.succ) = code n (fun i => b i.succ) := by
      split_ifs at h <;> omega
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih ht) j) i
    cases ha : a 0 <;> cases hb : b 0 <;> simp [ha, hb] at h ⊢ <;> omega

def stage (n : ℕ) : Finset ℕ := Finset.univ.image (code n)

@[simp] theorem stage_card (n : ℕ) : (stage n).card = 2 ^ n := by
  rw [stage, Finset.card_image_of_injective _ (code_injective n)]
  simp [Word]

theorem box_count (n d : ℕ) : Fintype.card (Fin d → ↥(stage n)) = 2 ^ (n * d) := by
  simp [pow_mul]

/-- The entire translated, rescaled Cantor copy stays in the Cantor set. -/
theorem cylinder_mem (n : ℕ) (w : Word n) {y : ℝ} (hy : y ∈ cantorSet) :
    ((code n w : ℝ) + y) / 3 ^ n ∈ cantorSet := by
  induction n generalizing y with
  | zero => simpa [code] using hy
  | succ n ih =>
    let d : ℝ := if w 0 then 2 else 0
    have hd : (d + y) / 3 ∈ cantorSet := by
      rw [cantorSet_eq_union_halves]
      unfold d
      split
      · exact Or.inr ⟨y, hy, rfl⟩
      · exact Or.inl ⟨y, hy, by simp⟩
    rw [code, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, apply_ite Nat.cast,
      Nat.cast_ofNat, Nat.cast_zero, pow_succ]
    convert ih (fun i => w i.succ) hd using 1
    unfold d
    field_simp
    ring

theorem endpoint_mem {n x : ℕ} (hx : x ∈ stage n) :
    (x : ℝ) / 3 ^ n ∈ cantorSet := by
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hx
  simpa using cylinder_mem n w zero_mem_cantorSet

/-- Finite scaling identity, with no passage to a Hausdorff measure. -/
theorem scaling (n : ℕ) (hn : 0 < n) :
    Real.log ((stage n).card : ℝ) / Real.log ((3 : ℝ) ^ n) =
      Real.log 2 / Real.log 3 := by
  rw [stage_card, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_pow]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn.ne')

/-- Concatenate two blocks in order of increasing significance. -/
def join (k : ℕ) : (m : ℕ) → Word m → Word k → Word (k + m)
  | 0, _, high => high
  | m + 1, low, high => Fin.cons (low 0) (join k m (fun i => low i.succ) high)

theorem code_join (k m : ℕ) (low : Word m) (high : Word k) :
    code (k + m) (join k m low high) = code m low + 3 ^ m * code k high := by
  induction m with
  | zero => simp [join, code]
  | succ m ih =>
    change code (k + m + 1) (join k (m + 1) low high) = _
    rw [join, code]
    simp only [Fin.cons_zero, Fin.cons_succ, ih, code, pow_succ]
    ring

theorem join_mod (k m : ℕ) (low : Word m) (high : Word k) :
    code (k + m) (join k m low high) % 3 ^ m = code m low := by
  rw [code_join, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (code_lt _ _)]

theorem join_bijective (k m : ℕ) :
    Function.Bijective (fun p : Word m × Word k => join k m p.1 p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Word, pow_add, Nat.mul_comm]⟩
  rintro ⟨a, b⟩ ⟨c, d⟩ (h : join k m a b = join k m c d)
  have h₁ := congrArg (fun w => code (k + m) w % 3 ^ m) h
  simp only [join_mod] at h₁
  obtain rfl := code_injective m h₁
  have h₂ := congrArg (code (k + m)) h
  rw [code_join, code_join] at h₂
  have hb := code_injective k (Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ m)
    (Nat.add_left_cancel h₂))
  rw [hb]

/-- Every allowed residue has precisely the same number of lifts. -/
theorem residue_card (k m : ℕ) (low : Word m) :
    ((stage (k + m)).filter (fun x => x % 3 ^ m = code m low)).card = 2 ^ k := by
  let f (b : Word k) := code (k + m) (join k m low b)
  have hf : Function.Injective f := by
    intro b d h
    exact congrArg Prod.snd ((join_bijective k m).1 (a₁ := (low, b)) (a₂ := (low, d))
      (code_injective (k + m) h))
  have hs : (stage (k + m)).filter (fun x => x % 3 ^ m = code m low) =
      Finset.univ.image f := by
    ext x
    simp only [Finset.mem_filter, stage, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨w, rfl⟩, h⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := (join_bijective k m).2 w
      change code (k + m) (join k m a b) % 3 ^ m = code m low at h
      rw [join_mod] at h
      obtain rfl := code_injective m h
      exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨⟨_, rfl⟩, join_mod k m low b⟩
  rw [hs, Finset.card_image_of_injective _ hf]
  simp [Word]

end InfoGeometry.Arithmetic.CantorLattice
