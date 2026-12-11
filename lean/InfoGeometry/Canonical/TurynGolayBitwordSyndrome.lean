/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.ExtendedBinaryGolay
import InfoGeometry.Canonical.BitwordCliffordPeirceAlgebra
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

/-!
# Turyn 3 × 8 = 24 Construction, Syndrome Quotient/Splitting, and Bitword Projectors

This module formalizes two connected layers for the extended binary Golay code
`𝒢₂₄ = ExtendedBinaryGolay.codeSubmodule ⊆ 𝔽₂²⁴`:

1. **Turyn `3 × 8 = 24` Construction & Equivalence (`F2`):**
   - The extended `[8, 4, 4]` Hamming code `H8` (first-order Reed–Muller `RM(1,3)`) and its
     twin `H8Twin` (`[I₄ | J₄ - I₄]`), both doubly even, self-dual, and minimum weight `4`,
     with intersection `H8 ⊓ H8Twin = Submodule.span F₂ {allOnes8}` of binary dimension `1`.
   - The `3 × 8 = 24` Turyn construction `turynBlockWord a b x = (a + x, b + x, a + b + x)`
     for `a, b ∈ H8` and `x ∈ H8Twin`, yielding a 12-dimensional, doubly even, self-dual
     submodule `turynGolaySubmodule ⊆ Word24` of minimum nonzero weight `8` (proved
     algebraically without `4096`-word enumeration).
   - An explicit coordinate permutation `turynPerm : Equiv.Perm (Fin 24)` inducing a linear
     isomorphism `turynEquivExtendedGolay : turynGolaySubmodule ≃ₗ[F₂] ExtendedBinaryGolay.codeSubmodule`,
     plus the three disjoint frame octads `frameOctad0`, `frameOctad1`, `frameOctad2` in
     `ExtendedBinaryGolay.codeSubmodule` summing to `1`.

2. **Syndrome Quotient/Splitting & 24-Bit FP32 Bitword Projectors (`F3`):**
   - `golaySyndromeMap : Word24 →ₗ[F₂] Message` with `LinearMap.ker golaySyndromeMap = codeSubmodule`,
     an explicit linear right inverse `syndromeSection : Message →ₗ[F₂] Word24` via the
     nonsingular `12 × 12` prefix matrix `golayPrefixMatrix`, the quotient isomorphism
     `(Word24 ⧸ codeSubmodule) ≃ₗ[F₂] Message`, and the splitting
     `word24SyndromeSplitting : Word24 ≃ₗ[F₂] codeSubmodule × Message` (together with
     `golay_selfDual_complement_obstruction` grounded in `codeSubmodule_selfDual`).
   - Syndrome projectors `syndromeProj s` and `golayCodeProj := syndromeProj 0` inside the
     24-bit register algebra `Matrix (Fin 24 → Fin 2) (Fin 24 → Fin 2) ℝ` built from
     `BitwordCliffordPeirceAlgebra.bitProj0` / `bitProj1` (with `1 + 23 = 24` FP32
     phase/payload decomposition), proved to be symmetric orthogonal idempotents summing to
     `1` of trace `4096`, satisfying exact conjugation shift laws under `bitOp k bitX` and
     `jwPlus k`, and annihilating single-bit errors (`golayCodeProj * bitOp k bitX * golayCodeProj = 0`).
-/

namespace InfoGeometry.Canonical.TurynGolayBitwordSyndrome

open scoped BigOperators Matrix
open InfoGeometry.Combinatorics
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Canonical.BitwordCliffordPeirceAlgebra

abbrev F₂ := ExtendedBinaryGolay.F₂
@[reducible] def Msg4 := Fin 4 → F₂
@[reducible] def Word8 := Fin 8 → F₂
@[reducible] def Msg12 := ExtendedBinaryGolay.Message
@[reducible] def Word24 := ExtendedBinaryGolay.Word24

/-! ## Section 1: Extended `[8, 4, 4]` Hamming Code `H8` and Twin `H8Twin` -/

section TwinHamming8

/-- Standard Reed–Muller `RM(1, 3)` generator rows for the `[8, 4, 4]` extended Hamming code. -/
def h8Basis : Fin 4 → Word8
  | 0 => ![1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => ![0, 0, 0, 0, 1, 1, 1, 1]
  | 2 => ![0, 0, 1, 1, 0, 0, 1, 1]
  | 3 => ![0, 1, 0, 1, 0, 1, 0, 1]

/-- Systematic twin `[I₄ | J₄ - I₄]` generator rows for `H8Twin` (`H8 ∩ H8Twin = span {1}`). -/
def h8TwinBasis : Fin 4 → Word8
  | 0 => ![1, 0, 0, 0, 1, 1, 0, 1]
  | 1 => ![0, 1, 0, 0, 1, 0, 1, 1]
  | 2 => ![0, 0, 1, 0, 1, 1, 1, 0]
  | 3 => ![0, 0, 0, 1, 0, 1, 1, 1]

/-- All-ones vector in `Word8`. -/
def allOnes8 : Word8 := (1 : Word8)

/-- Linear encoder for `H8`. -/
def h8Linear : Msg4 →ₗ[F₂] Word8 where
  toFun u := ∑ i : Fin 4, u i • h8Basis i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- Linear encoder for `H8Twin`. -/
def h8TwinLinear : Msg4 →ₗ[F₂] Word8 where
  toFun u := ∑ i : Fin 4, u i • h8TwinBasis i
  map_add' u v := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The `[8, 4, 4]` extended Hamming submodule `H8`. -/
def H8 : Submodule F₂ Word8 := h8Linear.range

/-- The twin `[8, 4, 4]` extended Hamming submodule `H8Twin`. -/
def H8Twin : Submodule F₂ Word8 := h8TwinLinear.range

/-- Binary dot-product bilinear form on `Word8`. -/
def dotBilin8 : LinearMap.BilinForm F₂ Word8 := dotProductBilin F₂ F₂

@[simp]
theorem dotBilin8_apply (u v : Word8) : dotBilin8 u v = dot u v :=
  rfl

theorem dotBilin8_nondegenerate : dotBilin8.Nondegenerate := by
  constructor
  · intro u hu
    funext i
    have hi := hu (Pi.single i (1 : F₂))
    simpa [dotBilin8, dot] using hi
  · intro v hv
    funext i
    have hi := hv (Pi.single i (1 : F₂))
    simpa [dotBilin8, dot, mul_comm] using hi

private theorem h8Linear_ker_zero : ∀ u : Msg4, h8Linear u = 0 → u = 0 := by
  decide

private theorem h8TwinLinear_ker_zero : ∀ u : Msg4, h8TwinLinear u = 0 → u = 0 := by
  decide

theorem h8Linear_injective : Function.Injective h8Linear := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  exact h8Linear_ker_zero u (LinearMap.mem_ker.mp hu)

theorem h8TwinLinear_injective : Function.Injective h8TwinLinear := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro u hu
  exact h8TwinLinear_ker_zero u (LinearMap.mem_ker.mp hu)

theorem finrank_H8 : Module.finrank F₂ H8 = 4 := by
  rw [H8, LinearMap.finrank_range_of_inj h8Linear_injective]
  simp [Msg4]

theorem finrank_H8Twin : Module.finrank F₂ H8Twin = 4 := by
  rw [H8Twin, LinearMap.finrank_range_of_inj h8TwinLinear_injective]
  simp [Msg4]

theorem H8_card : Nat.card H8 = 16 := by
  have e : Msg4 ≃ₗ[F₂] H8 := LinearEquiv.ofInjective h8Linear h8Linear_injective
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  norm_num

theorem H8Twin_card : Nat.card H8Twin = 16 := by
  have e : Msg4 ≃ₗ[F₂] H8Twin := LinearEquiv.ofInjective h8TwinLinear h8TwinLinear_injective
  rw [← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]
  norm_num

private theorem h8Linear_four_dvd : ∀ u : Msg4, 4 ∣ hammingWeight (h8Linear u) := by
  decide

private theorem h8TwinLinear_four_dvd : ∀ u : Msg4, 4 ∣ hammingWeight (h8TwinLinear u) := by
  decide

private theorem h8Linear_minWeight : ∀ u : Msg4, h8Linear u ≠ 0 → 4 ≤ hammingWeight (h8Linear u) := by
  decide

private theorem h8TwinLinear_minWeight :
    ∀ u : Msg4, h8TwinLinear u ≠ 0 → 4 ≤ hammingWeight (h8TwinLinear u) := by
  decide

private theorem h8Linear_weight_cases :
    ∀ u : Msg4,
      hammingWeight (h8Linear u) = 0 ∨
        hammingWeight (h8Linear u) = 4 ∨
        hammingWeight (h8Linear u) = 8 := by
  decide

private theorem h8TwinLinear_weight_cases :
    ∀ u : Msg4,
      hammingWeight (h8TwinLinear u) = 0 ∨
        hammingWeight (h8TwinLinear u) = 4 ∨
        hammingWeight (h8TwinLinear u) = 8 := by
  decide

theorem H8_four_dvd_hammingWeight (a : Word8) (ha : a ∈ H8) : 4 ∣ hammingWeight a := by
  rcases ha with ⟨u, rfl⟩
  exact h8Linear_four_dvd u

theorem H8Twin_four_dvd_hammingWeight (x : Word8) (hx : x ∈ H8Twin) : 4 ∣ hammingWeight x := by
  rcases hx with ⟨u, rfl⟩
  exact h8TwinLinear_four_dvd u

theorem H8_even_hammingWeight (a : Word8) (ha : a ∈ H8) : Even (hammingWeight a) := by
  rcases H8_four_dvd_hammingWeight a ha with ⟨k, hk⟩
  exact ⟨2 * k, by omega⟩

theorem H8Twin_even_hammingWeight (x : Word8) (hx : x ∈ H8Twin) : Even (hammingWeight x) := by
  rcases H8Twin_four_dvd_hammingWeight x hx with ⟨k, hk⟩
  exact ⟨2 * k, by omega⟩

theorem H8_minWeight (a : Word8) (ha : a ∈ H8) (hne : a ≠ 0) : 4 ≤ hammingWeight a := by
  rcases ha with ⟨u, rfl⟩
  exact h8Linear_minWeight u hne

theorem H8Twin_minWeight (x : Word8) (hx : x ∈ H8Twin) (hne : x ≠ 0) : 4 ≤ hammingWeight x := by
  rcases hx with ⟨u, rfl⟩
  exact h8TwinLinear_minWeight u hne

theorem H8_exists_weight_four : ∃ a ∈ H8, hammingWeight a = 4 := by
  refine ⟨h8Linear (Pi.single 1 1), ⟨Pi.single 1 1, rfl⟩, ?_⟩
  decide

theorem H8Twin_exists_weight_four : ∃ x ∈ H8Twin, hammingWeight x = 4 := by
  refine ⟨h8TwinLinear (Pi.single 0 1), ⟨Pi.single 0 1, rfl⟩, ?_⟩
  decide

private theorem h8Basis_dot_zero : ∀ i j : Fin 4, dot (h8Basis i) (h8Basis j) = 0 := by
  decide

private theorem h8TwinBasis_dot_zero : ∀ i j : Fin 4, dot (h8TwinBasis i) (h8TwinBasis j) = 0 := by
  decide

private theorem h8Linear_dot_zero (u v : Msg4) : dot (h8Linear u) (h8Linear v) = 0 := by
  change dot (∑ i : Fin 4, u i • h8Basis i) (∑ j : Fin 4, v j • h8Basis j) = 0
  rw [dot_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dot_sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dot_smul_left, dot_smul_right, h8Basis_dot_zero i j, mul_zero, mul_zero]

private theorem h8TwinLinear_dot_zero (u v : Msg4) :
    dot (h8TwinLinear u) (h8TwinLinear v) = 0 := by
  change dot (∑ i : Fin 4, u i • h8TwinBasis i) (∑ j : Fin 4, v j • h8TwinBasis j) = 0
  rw [dot_sum_left]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [dot_sum_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dot_smul_left, dot_smul_right, h8TwinBasis_dot_zero i j, mul_zero, mul_zero]

theorem H8_dot_zero {a b : Word8} (ha : a ∈ H8) (hb : b ∈ H8) : dot a b = 0 := by
  rcases ha with ⟨u, rfl⟩
  rcases hb with ⟨v, rfl⟩
  exact h8Linear_dot_zero u v

theorem H8Twin_dot_zero {x y : Word8} (hx : x ∈ H8Twin) (hy : y ∈ H8Twin) : dot x y = 0 := by
  rcases hx with ⟨u, rfl⟩
  rcases hy with ⟨v, rfl⟩
  exact h8TwinLinear_dot_zero u v

theorem H8_selfDual : H8 = dotBilin8.orthogonal H8 := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    exact H8_dot_zero hv hu
  · rw [dotBilin8.finrank_orthogonal dotBilin8_nondegenerate H8, finrank_H8]
    simp [Word8]

theorem H8Twin_selfDual : H8Twin = dotBilin8.orthogonal H8Twin := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    exact H8Twin_dot_zero hv hu
  · rw [dotBilin8.finrank_orthogonal dotBilin8_nondegenerate H8Twin, finrank_H8Twin]
    simp [Word8]

theorem allOnes8_mem_H8 : allOnes8 ∈ H8 := by
  refine ⟨Pi.single 0 1, ?_⟩
  decide

theorem allOnes8_mem_H8Twin : allOnes8 ∈ H8Twin := by
  refine ⟨fun _ => 1, ?_⟩
  decide

theorem hammingWeight_allOnes8 : hammingWeight allOnes8 = 8 := by
  decide

private theorem h8TwinLinear_prefix (u : Msg4) (i : Fin 4) :
    h8TwinLinear u ⟨i.val, by omega⟩ = u i := by
  revert u i
  decide

theorem mem_H8Twin_iff (w : Word8) :
    w ∈ H8Twin ↔ w = h8TwinLinear (fun i : Fin 4 => w ⟨i.val, by omega⟩) := by
  constructor
  · rintro ⟨u, rfl⟩
    congr 1
    funext i
    exact (h8TwinLinear_prefix u i).symm
  · intro hw
    rw [hw]
    exact ⟨fun i => w ⟨i.val, by omega⟩, rfl⟩

private theorem h8_inter_h8Twin_aux :
    ∀ u : Msg4,
      h8Linear u = h8TwinLinear (fun i : Fin 4 => h8Linear u ⟨i.val, by omega⟩) →
        h8Linear u = 0 ∨ h8Linear u = allOnes8 := by
  decide

theorem H8_inf_H8Twin_eq_span_allOnes8 : H8 ⊓ H8Twin = Submodule.span F₂ {allOnes8} := by
  apply le_antisymm
  · intro w hw
    rcases hw.1 with ⟨u, rfl⟩
    have htwin : h8Linear u = h8TwinLinear (fun i : Fin 4 => h8Linear u ⟨i.val, by omega⟩) :=
      (mem_H8Twin_iff (h8Linear u)).mp hw.2
    rcases h8_inter_h8Twin_aux u htwin with h0 | h1
    · rw [h0]
      exact Submodule.zero_mem _
    · rw [h1]
      exact Submodule.subset_span (Set.mem_singleton allOnes8)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact ⟨allOnes8_mem_H8, allOnes8_mem_H8Twin⟩

theorem finrank_H8_inf_H8Twin :
    Module.finrank F₂ (H8 ⊓ H8Twin : Submodule F₂ Word8) = 1 := by
  rw [H8_inf_H8Twin_eq_span_allOnes8]
  have hne : allOnes8 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [allOnes8] at h0
  exact finrank_span_singleton hne

theorem card_H8_inf_H8Twin :
    Nat.card (H8 ⊓ H8Twin : Submodule F₂ Word8) = 2 := by
  have hne : allOnes8 ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [allOnes8] at h0
  have hinj : Function.Injective (LinearMap.toSpanSingleton F₂ Word8 allOnes8) := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [allOnes8] using h0
  have hrange : (LinearMap.toSpanSingleton F₂ Word8 allOnes8).range = Submodule.span F₂ {allOnes8} := by
    ext w
    simp [LinearMap.mem_range, Submodule.mem_span_singleton, LinearMap.toSpanSingleton_apply]
  have e : F₂ ≃ₗ[F₂] Submodule.span F₂ {allOnes8} :=
    (LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange)
  rw [H8_inf_H8Twin_eq_span_allOnes8, ← Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card,
    ZMod.card]

end TwinHamming8

/-! ## Section 2: Turyn `3 × 8 = 24` Construction and `ExtendedBinaryGolay` Equivalence -/

section TurynGolay

/-- Concatenate three 8-bit blocks into a 24-bit word (`0..7`, `8..15`, `16..23`). -/
def concat3 (u₀ u₁ u₂ : Word8) : Word24 :=
  fun i =>
    if h0 : i.val < 8 then u₀ ⟨i.val, h0⟩
    else if h1 : i.val < 16 then u₁ ⟨i.val - 8, by omega⟩
    else u₂ ⟨i.val - 16, by omega⟩

/-- Extract block `0` (`0..7`) of a 24-bit word. -/
def block0 (w : Word24) : Word8 := fun j => w ⟨j.val, by omega⟩

/-- Extract block `1` (`8..15`) of a 24-bit word. -/
def block1 (w : Word24) : Word8 := fun j => w ⟨j.val + 8, by omega⟩

/-- Extract block `2` (`16..23`) of a 24-bit word. -/
def block2 (w : Word24) : Word8 := fun j => w ⟨j.val + 16, by omega⟩

@[simp]
theorem block0_concat3 (u₀ u₁ u₂ : Word8) : block0 (concat3 u₀ u₁ u₂) = u₀ := by
  funext j
  have h0 : j.val < 8 := j.isLt
  simp [block0, concat3, h0]

@[simp]
theorem block1_concat3 (u₀ u₁ u₂ : Word8) : block1 (concat3 u₀ u₁ u₂) = u₁ := by
  funext j
  have h0 : ¬ (j.val + 8 < 8) := by omega
  have h1 : j.val + 8 < 16 := by omega
  simp [block1, concat3, h0, h1]

@[simp]
theorem block2_concat3 (u₀ u₁ u₂ : Word8) : block2 (concat3 u₀ u₁ u₂) = u₂ := by
  funext j
  have h0 : ¬ (j.val + 16 < 8) := by omega
  have h1 : ¬ (j.val + 16 < 16) := by omega
  simp [block2, concat3, h0, h1]

theorem concat3_blocks (w : Word24) : concat3 (block0 w) (block1 w) (block2 w) = w := by
  funext i
  dsimp [concat3, block0, block1, block2]
  split_ifs with h0 h1
  · rfl
  · congr 1; apply Fin.ext; simp; omega
  · congr 1; apply Fin.ext; simp; omega

theorem concat3_inj {u₀ u₁ u₂ v₀ v₁ v₂ : Word8}
    (h : concat3 u₀ u₁ u₂ = concat3 v₀ v₁ v₂) : u₀ = v₀ ∧ u₁ = v₁ ∧ u₂ = v₂ := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using congrArg block0 h
  · simpa using congrArg block1 h
  · simpa using congrArg block2 h

@[simp]
theorem concat3_zero : concat3 (0 : Word8) 0 0 = 0 := by
  funext i
  dsimp [concat3]
  split_ifs <;> rfl

theorem concat3_add (u₀ u₁ u₂ v₀ v₁ v₂ : Word8) :
    concat3 u₀ u₁ u₂ + concat3 v₀ v₁ v₂ = concat3 (u₀ + v₀) (u₁ + v₁) (u₂ + v₂) := by
  funext i
  dsimp [concat3]
  split_ifs <;> rfl

theorem concat3_smul (c : F₂) (u₀ u₁ u₂ : Word8) :
    c • concat3 u₀ u₁ u₂ = concat3 (c • u₀) (c • u₁) (c • u₂) := by
  funext i
  dsimp [concat3]
  split_ifs <;> rfl

theorem hammingWeight_concat3 (u₀ u₁ u₂ : Word8) :
    hammingWeight (concat3 u₀ u₁ u₂) =
      hammingWeight u₀ + hammingWeight u₁ + hammingWeight u₂ := by
  let S : Finset (Fin 24) := Finset.univ.filter fun i => concat3 u₀ u₁ u₂ i ≠ 0
  let S₀ : Finset (Fin 24) := Finset.univ.filter fun i => i.val < 8 ∧ concat3 u₀ u₁ u₂ i ≠ 0
  let S₁ : Finset (Fin 24) :=
    Finset.univ.filter fun i => 8 ≤ i.val ∧ i.val < 16 ∧ concat3 u₀ u₁ u₂ i ≠ 0
  let S₂ : Finset (Fin 24) := Finset.univ.filter fun i => 16 ≤ i.val ∧ concat3 u₀ u₁ u₂ i ≠ 0
  have hS : S = S₀ ∪ (S₁ ∪ S₂) := by
    ext i
    simp only [S, S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h8 : i.val < 8
    · have h16 : i.val < 16 := by omega
      have hn8 : ¬ (8 ≤ i.val) := by omega
      have hn16 : ¬ (16 ≤ i.val) := by omega
      simp [h8, hn8, hn16]
    · by_cases h16 : i.val < 16
      · have hge8 : 8 ≤ i.val := by omega
        have hn16 : ¬ (16 ≤ i.val) := by omega
        simp [h8, hge8, h16, hn16]
      · have hge16 : 16 ≤ i.val := by omega
        simp [h8, h16, hge16]
  have hd12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [S₁, S₂, Finset.mem_filter] at hi hj
    omega
  have hd012 : Disjoint S₀ (S₁ ∪ S₂) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [S₀, S₁, S₂, Finset.mem_union, Finset.mem_filter] at hi hj
    omega
  have hc0 : S₀.card = hammingWeight u₀ := by
    refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2.1⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hi8, hne⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [concat3, hi8] using hne
    · intro i₁ _ i₂ _ heq
      exact Fin.ext (congrArg (fun x : Fin 8 => x.val) heq)
    · intro j hj
      refine ⟨⟨j.val, by omega⟩, ?_, Fin.ext rfl⟩
      simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨j.isLt, ?_⟩
      simpa [concat3, j.isLt] using (Finset.mem_filter.mp hj).2
  have hc1 : S₁.card = hammingWeight u₁ := by
    refine Finset.card_bij
      (fun i hi => ⟨i.val - 8, by have := (Finset.mem_filter.mp hi).2.2.1; omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hge, hlt, hne⟩
      have hn8 : ¬ i.val < 8 := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [concat3, hn8, hlt] using hne
    · intro i₁ hi₁ i₂ hi₂ heq
      have hge1 := (Finset.mem_filter.mp hi₁).2.1
      have hge2 := (Finset.mem_filter.mp hi₂).2.1
      have hval := congrArg (fun x : Fin 8 => x.val) heq
      dsimp at hval
      apply Fin.ext
      omega
    · intro j hj
      refine ⟨⟨j.val + 8, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      have hn8 : ¬ (j.val + 8 < 8) := by omega
      have hlt16 : j.val + 8 < 16 := by omega
      refine ⟨by omega, hlt16, ?_⟩
      simpa [concat3, hn8, hlt16] using (Finset.mem_filter.mp hj).2
  have hc2 : S₂.card = hammingWeight u₂ := by
    refine Finset.card_bij
      (fun i hi => ⟨i.val - 16, by omega⟩) ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hge, hne⟩
      have hn8 : ¬ i.val < 8 := by omega
      have hn16 : ¬ i.val < 16 := by omega
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [concat3, hn8, hn16] using hne
    · intro i₁ hi₁ i₂ hi₂ heq
      have hge1 := (Finset.mem_filter.mp hi₁).2.1
      have hge2 := (Finset.mem_filter.mp hi₂).2.1
      have hval := congrArg (fun x : Fin 8 => x.val) heq
      dsimp at hval
      apply Fin.ext
      omega
    · intro j hj
      refine ⟨⟨j.val + 16, by omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
      have hn8 : ¬ (j.val + 16 < 8) := by omega
      have hn16 : ¬ (j.val + 16 < 16) := by omega
      refine ⟨by omega, ?_⟩
      simpa [concat3, hn8, hn16] using (Finset.mem_filter.mp hj).2
  change S.card = _
  rw [hS, Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd12, hc0, hc1, hc2]
  omega

theorem dot_concat3 (u₀ u₁ u₂ v₀ v₁ v₂ : Word8) :
    dot (concat3 u₀ u₁ u₂) (concat3 v₀ v₁ v₂) = dot u₀ v₀ + dot u₁ v₁ + dot u₂ v₂ := by
  have hsum : ∀ f : Fin 24 → F₂,
      ∑ i : Fin 24, f i =
        (∑ j : Fin 8, f ⟨j.val, by omega⟩) +
        (∑ j : Fin 8, f ⟨j.val + 8, by omega⟩) +
        (∑ j : Fin 8, f ⟨j.val + 16, by omega⟩) := by
    intro f
    have hsplit : (∑ i : Fin 24, f i) =
        ∑ i : Fin 16, f ⟨i.val, by omega⟩ + ∑ j : Fin 8, f ⟨j.val + 16, by omega⟩ := by
      have h := Fin.sum_univ_add (fun i : Fin (16 + 8) => f ⟨i.val, i.isLt⟩)
      refine h.trans (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_))
      exact congrArg f (Fin.ext (by dsimp; omega))
    have hsplit0 : (∑ i : Fin 16, f ⟨i.val, by omega⟩) =
        ∑ j : Fin 8, f ⟨j.val, by omega⟩ + ∑ j : Fin 8, f ⟨j.val + 8, by omega⟩ := by
      have h := Fin.sum_univ_add (fun i : Fin (8 + 8) => f ⟨i.val, by omega⟩)
      refine h.trans (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_))
      exact congrArg f (Fin.ext (by dsimp; omega))
    rw [hsplit, hsplit0]
  dsimp [dot]
  rw [hsum]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : j.val < 8 := j.isLt
    simp [concat3, h0]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ¬ (j.val + 8 < 8) := by omega
    have h1 : j.val + 8 < 16 := by omega
    simp [concat3, h0, h1]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h0 : ¬ (j.val + 16 < 8) := by omega
    have h1 : ¬ (j.val + 16 < 16) := by omega
    simp [concat3, h0, h1]

/-- Turyn's `3 × 8 = 24` block word: `(a + x, b + x, a + b + x)`. -/
def turynBlockWord (a b x : Word8) : Word24 :=
  concat3 (a + x) (b + x) (a + b + x)

theorem turynBlockWord_add (a₁ b₁ x₁ a₂ b₂ x₂ : Word8) :
    turynBlockWord a₁ b₁ x₁ + turynBlockWord a₂ b₂ x₂ =
      turynBlockWord (a₁ + a₂) (b₁ + b₂) (x₁ + x₂) := by
  dsimp [turynBlockWord]
  rw [concat3_add]
  congr 1 <;> abel

theorem turynBlockWord_smul (c : F₂) (a b x : Word8) :
    c • turynBlockWord a b x = turynBlockWord (c • a) (c • b) (c • x) := by
  dsimp [turynBlockWord]
  rw [concat3_smul, smul_add, smul_add, smul_add, smul_add]

theorem turynBlockWord_block_sum (a b x : Word8) :
    block0 (turynBlockWord a b x) + block1 (turynBlockWord a b x) +
      block2 (turynBlockWord a b x) = x := by
  dsimp [turynBlockWord]
  rw [block0_concat3, block1_concat3, block2_concat3]
  funext j
  have htwo : ∀ y : F₂, y + y = 0 := fun y => by
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  have h1 : a j + x j + (b j + x j) + (a j + b j + x j) =
      (a j + a j) + (b j + b j) + (x j + x j) + x j := by ring
  change a j + x j + (b j + x j) + (a j + b j + x j) = x j
  rw [h1, htwo (a j), htwo (b j), htwo (x j), zero_add, zero_add, zero_add]

@[simp] private theorem block0_zero : block0 0 = 0 := rfl
@[simp] private theorem block1_zero : block1 0 = 0 := rfl
@[simp] private theorem block2_zero : block2 0 = 0 := rfl

theorem turynBlockWord_eq_zero_iff (a b x : Word8) :
    turynBlockWord a b x = 0 ↔ a = 0 ∧ b = 0 ∧ x = 0 := by
  constructor
  · intro h
    have hx : x = 0 := by
      have hs := turynBlockWord_block_sum a b x
      rw [h] at hs
      simpa using hs.symm
    subst hx
    have h0 := congrArg block0 h
    have h1 := congrArg block1 h
    have ha : a = 0 := by simpa [turynBlockWord] using h0
    have hb : b = 0 := by simpa [turynBlockWord] using h1
    exact ⟨ha, hb, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    simp [turynBlockWord]

/-- The 12-bit linear Turyn encoder `(u, v, t) ↦ turynBlockWord (h8Linear u) (h8Linear v) (h8TwinLinear t)`. -/
def turynEncode (m : Msg12) : Word24 :=
  let u : Msg4 := fun i => m ⟨i.val, by omega⟩
  let v : Msg4 := fun i => m ⟨i.val + 4, by omega⟩
  let t : Msg4 := fun i => m ⟨i.val + 8, by omega⟩
  turynBlockWord (h8Linear u) (h8Linear v) (h8TwinLinear t)

/-- `turynEncode` as a native `F₂`-linear map. -/
def turynEncodeLinear : Msg12 →ₗ[F₂] Word24 where
  toFun := turynEncode
  map_add' m n := by
    dsimp [turynEncode]
    rw [turynBlockWord_add, ← map_add h8Linear, ← map_add h8Linear, ← map_add h8TwinLinear]
    rfl
  map_smul' c m := by
    dsimp [turynEncode]
    rw [turynBlockWord_smul, ← map_smul h8Linear, ← map_smul h8Linear, ← map_smul h8TwinLinear]
    rfl

/-- The Turyn `3 × 8 = 24` Golay submodule in `Word24`. -/
def turynGolaySubmodule : Submodule F₂ Word24 := turynEncodeLinear.range

theorem mem_turynGolaySubmodule_iff (w : Word24) :
    w ∈ turynGolaySubmodule ↔ ∃ a ∈ H8, ∃ b ∈ H8, ∃ x ∈ H8Twin, w = turynBlockWord a b x := by
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨h8Linear (fun i => m ⟨i.val, by omega⟩), ⟨_, rfl⟩,
      h8Linear (fun i => m ⟨i.val + 4, by omega⟩), ⟨_, rfl⟩,
      h8TwinLinear (fun i => m ⟨i.val + 8, by omega⟩), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨a, ⟨u, rfl⟩, b, ⟨v, rfl⟩, x, ⟨t, rfl⟩, rfl⟩
    let m : Msg12 := fun k =>
      if h0 : k.val < 4 then u ⟨k.val, h0⟩
      else if h1 : k.val < 8 then v ⟨k.val - 4, by omega⟩
      else t ⟨k.val - 8, by omega⟩
    refine ⟨m, ?_⟩
    change turynEncode m = _
    dsimp [turynEncode]
    have hu : (fun i : Fin 4 => m ⟨i.val, by omega⟩) = u := by
      funext i
      have hi4 : i.val < 4 := i.isLt
      simp [m, hi4]
    have hv : (fun i : Fin 4 => m ⟨i.val + 4, by omega⟩) = v := by
      funext i
      have hn4 : ¬ (i.val + 4 < 4) := by omega
      have hi8 : i.val + 4 < 8 := by omega
      simp [m, hn4, hi8]
    have ht : (fun i : Fin 4 => m ⟨i.val + 8, by omega⟩) = t := by
      funext i
      have hn4 : ¬ (i.val + 8 < 4) := by omega
      have hn8 : ¬ (i.val + 8 < 8) := by omega
      simp [m, hn4, hn8]
    rw [hu, hv, ht]

theorem turynEncodeLinear_injective : Function.Injective turynEncodeLinear := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro m hm
  have hz : turynEncode m = 0 := LinearMap.mem_ker.mp hm
  dsimp [turynEncode] at hz
  rw [turynBlockWord_eq_zero_iff] at hz
  rcases hz with ⟨ha, hb, hx⟩
  have hu : (fun i : Fin 4 => m ⟨i.val, by omega⟩) = 0 := h8Linear_injective (by simpa using ha)
  have hv : (fun i : Fin 4 => m ⟨i.val + 4, by omega⟩) = 0 := h8Linear_injective (by simpa using hb)
  have ht : (fun i : Fin 4 => m ⟨i.val + 8, by omega⟩) = 0 :=
    h8TwinLinear_injective (by simpa using hx)
  funext k
  by_cases hk4 : k.val < 4
  · simpa using congrFun hu ⟨k.val, hk4⟩
  · by_cases hk8 : k.val < 8
    · have := congrFun hv ⟨k.val - 4, by omega⟩
      have hidx : (⟨(⟨k.val - 4, by omega⟩ : Fin 4).val + 4, by omega⟩ : Fin 12) = k :=
        Fin.ext (by simp; omega)
      simpa [hidx] using this
    · have := congrFun ht ⟨k.val - 8, by omega⟩
      have hidx : (⟨(⟨k.val - 8, by omega⟩ : Fin 4).val + 8, by omega⟩ : Fin 12) = k :=
        Fin.ext (by simp; omega)
      simpa [hidx] using this

theorem finrank_turynGolaySubmodule : Module.finrank F₂ turynGolaySubmodule = 12 := by
  rw [turynGolaySubmodule, LinearMap.finrank_range_of_inj turynEncodeLinear_injective]
  simp [Msg12]

private theorem f2_eq_zero_or_one (x : F₂) : x = 0 ∨ x = 1 := by
  have hx : x.val < 2 := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1) with h0 | h1
  · exact Or.inl ((ZMod.val_eq_zero x).mp h0)
  · exact Or.inr ((ZMod.val_eq_one (by decide) x).mp h1)

private def wordSupport8 (w : Word8) : Finset (Fin 8) :=
  Finset.univ.filter fun i => w i ≠ 0

private def wordOverlap8 (u v : Word8) : Finset (Fin 8) :=
  Finset.univ.filter fun i => u i ≠ 0 ∧ v i ≠ 0

private theorem wordSupport8_add (u v : Word8) :
    wordSupport8 (u + v) =
      (wordSupport8 u \ wordSupport8 v) ∪ (wordSupport8 v \ wordSupport8 u) := by
  have hchar : (1 : F₂) + 1 = 0 := by
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  ext i
  rcases f2_eq_zero_or_one (u i) with hu | hu <;>
    rcases f2_eq_zero_or_one (v i) with hv | hv <;>
      simp [wordSupport8, hu, hv, hchar]

private theorem hammingWeight_add_formula8 (u v : Word8) :
    hammingWeight (u + v) + 2 * (wordOverlap8 u v).card =
      hammingWeight u + hammingWeight v := by
  let su := wordSupport8 u
  let sv := wordSupport8 v
  let si := wordOverlap8 u v
  have hsi : si = su ∩ sv := by
    ext i
    simp [si, su, sv, wordSupport8, wordOverlap8]
  have hdis : Disjoint (su \ sv) (sv \ su) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_sdiff] at hi hj
    exact hj.2 hi.1
  change (wordSupport8 (u + v)).card + 2 * si.card = su.card + sv.card
  have hleu : (sv ∩ su).card ≤ su.card := Finset.card_le_card Finset.inter_subset_right
  have hlev : (sv ∩ su).card ≤ sv.card := Finset.card_le_card Finset.inter_subset_left
  rw [wordSupport8_add, Finset.card_union_of_disjoint hdis,
    Finset.card_sdiff, Finset.card_sdiff, hsi, Finset.inter_comm su sv]
  omega

private theorem card_wordOverlap8_eq_sum (u v : Word8) :
    (wordOverlap8 u v).card =
      ∑ j : Fin 8, if u j ≠ 0 ∧ v j ≠ 0 then 1 else 0 := by
  rw [wordOverlap8, Finset.card_filter]

private theorem overlap8_triple_even (a b x : Word8) :
    Even ((wordOverlap8 a x).card + (wordOverlap8 b x).card + (wordOverlap8 (a + b) x).card) := by
  rw [card_wordOverlap8_eq_sum, card_wordOverlap8_eq_sum, card_wordOverlap8_eq_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hchar : (1 : F₂) + 1 = 0 := by
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  have hterm : ∀ j : Fin 8,
      2 ∣ ((if a j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
        (if b j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
        (if (a + b) j ≠ 0 ∧ x j ≠ 0 then 1 else 0)) := by
    intro j
    change 2 ∣ ((if a j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
      (if b j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
      (if a j + b j ≠ 0 ∧ x j ≠ 0 then 1 else 0))
    rcases f2_eq_zero_or_one (a j) with ha | ha <;>
      rcases f2_eq_zero_or_one (b j) with hb | hb <;>
      rcases f2_eq_zero_or_one (x j) with hx | hx <;>
      simp [ha, hb, hx, hchar]
  have hdvd : 2 ∣ ∑ j : Fin 8,
      ((if a j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
        (if b j ≠ 0 ∧ x j ≠ 0 then 1 else 0) +
        (if (a + b) j ≠ 0 ∧ x j ≠ 0 then 1 else 0)) :=
    Finset.dvd_sum fun j _ => hterm j
  rcases hdvd with ⟨k, hk⟩
  exact ⟨k, by omega⟩

theorem turynGolaySubmodule_four_dvd_hammingWeight :
    ∀ w ∈ turynGolaySubmodule, 4 ∣ hammingWeight w := by
  intro w hw
  rcases (mem_turynGolaySubmodule_iff w).mp hw with ⟨a, ha, b, hb, x, hx, rfl⟩
  dsimp [turynBlockWord]
  rw [hammingWeight_concat3]
  have h1 := hammingWeight_add_formula8 a x
  have h2 := hammingWeight_add_formula8 b x
  have h3 := hammingWeight_add_formula8 (a + b) x
  rcases H8_four_dvd_hammingWeight a ha with ⟨ka, hka⟩
  rcases H8_four_dvd_hammingWeight b hb with ⟨kb, hkb⟩
  rcases H8_four_dvd_hammingWeight (a + b) (H8.add_mem ha hb) with ⟨kab, hkab⟩
  rcases H8Twin_four_dvd_hammingWeight x hx with ⟨kx, hkx⟩
  rcases overlap8_triple_even a b x with ⟨kc, hkc⟩
  refine ⟨ka + kb + kab + 3 * kx - kc, ?_⟩
  omega

theorem turynBlockWord_block_even_weight {a b x : Word8}
    (ha : a ∈ H8) (hb : b ∈ H8) (hx : x ∈ H8Twin) :
    Even (hammingWeight (block0 (turynBlockWord a b x))) ∧
      Even (hammingWeight (block1 (turynBlockWord a b x))) ∧
      Even (hammingWeight (block2 (turynBlockWord a b x))) := by
  dsimp [turynBlockWord]
  rw [block0_concat3, block1_concat3, block2_concat3]
  have heven : ∀ u v : Word8, Even (hammingWeight u) → Even (hammingWeight v) →
      Even (hammingWeight (u + v)) := by
    intro u v ⟨ku, hku⟩ ⟨kv, hkv⟩
    have hf := hammingWeight_add_formula8 u v
    refine ⟨ku + kv - (wordOverlap8 u v).card, ?_⟩
    omega
  exact ⟨heven a x (H8_even_hammingWeight a ha) (H8Twin_even_hammingWeight x hx),
    heven b x (H8_even_hammingWeight b hb) (H8Twin_even_hammingWeight x hx),
    heven (a + b) x (H8_even_hammingWeight (a + b) (H8.add_mem ha hb))
      (H8Twin_even_hammingWeight x hx)⟩

theorem dot_turynBlockWord (a b x c d y : Word8) :
    dot (turynBlockWord a b x) (turynBlockWord c d y) =
      dot a d + dot b c + dot x y := by
  dsimp [turynBlockWord]
  rw [dot_concat3]
  have htwo : ∀ z : F₂, z + z = 0 := fun z => by
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  have hcalc : dot (a + x) (c + y) + dot (b + x) (d + y) + dot (a + b + x) (c + d + y) =
      (dot a c + dot a c) + (dot b d + dot b d) +
      (dot a y + dot a y) + (dot b y + dot b y) +
      (dot x c + dot x c) + (dot x d + dot x d) +
      (dot x y + dot x y) +
      (dot a d + dot b c + dot x y) := by
    dsimp [dot]
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  rw [hcalc, htwo (dot a c), htwo (dot b d), htwo (dot a y), htwo (dot b y),
    htwo (dot x c), htwo (dot x d), htwo (dot x y)]
  simp only [zero_add]

theorem turynGolaySubmodule_selfDual :
    turynGolaySubmodule = dotBilin.orthogonal turynGolaySubmodule := by
  apply Submodule.eq_of_le_of_finrank_eq
  · intro u hu
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    rcases (mem_turynGolaySubmodule_iff v).mp hv with ⟨a, ha, b, hb, x, hx, rfl⟩
    rcases (mem_turynGolaySubmodule_iff u).mp hu with ⟨c, hc, d, hd, y, hy, rfl⟩
    change dot (turynBlockWord a b x) (turynBlockWord c d y) = 0
    rw [dot_turynBlockWord, H8_dot_zero ha hd, H8_dot_zero hb hc, H8Twin_dot_zero hx hy]
    simp
  · rw [dotBilin.finrank_orthogonal dotBilin_nondegenerate turynGolaySubmodule,
      finrank_turynGolaySubmodule]
    simp

private theorem add_eq_zero_iff_eq_f2 (u v : Word8) : u + v = 0 ↔ u = v := by
  constructor
  · intro h
    funext j
    have hj : u j + v j = 0 := congrFun h j
    have h2 : v j + v j = 0 := by
      rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
    calc
      u j = u j + (v j + v j) := by rw [h2, add_zero]
      _ = (u j + v j) + v j := by ring
      _ = v j := by rw [hj, zero_add]
  · intro h
    subst h
    funext j
    change u j + u j = 0
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]

private theorem even_pos_ge_two {n : ℕ} (he : Even n) (hp : 0 < n) : 2 ≤ n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hp
  rcases he with ⟨k, hk⟩
  omega

theorem turynGolaySubmodule_minWeight :
    ∀ w ∈ turynGolaySubmodule, w ≠ 0 → 8 ≤ hammingWeight w := by
  intro w hw hne
  have h4 := turynGolaySubmodule_four_dvd_hammingWeight w hw
  rcases (mem_turynGolaySubmodule_iff w).mp hw with ⟨a, ha, b, hb, x, hx, rfl⟩
  have hwt : hammingWeight (turynBlockWord a b x) =
      hammingWeight (a + x) + hammingWeight (b + x) + hammingWeight (a + b + x) := by
    dsimp [turynBlockWord]
    exact hammingWeight_concat3 _ _ _
  rw [hwt]
  by_cases hx0 : x = 0
  · subst hx0
    simp only [add_zero]
    have habne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (by simp [turynBlockWord, h.1, h.2])
    by_cases ha0 : a = 0
    · have hb0 : b ≠ 0 := by rcases habne with h | h <;> [exact absurd ha0 h; exact h]
      have hwb := H8_minWeight b hb hb0
      have hwab : 4 ≤ hammingWeight (a + b) := by
        simpa [ha0] using hwb
      omega
    · by_cases hb0 : b = 0
      · have hwa := H8_minWeight a ha ha0
        have hwab : 4 ≤ hammingWeight (a + b) := by
          simpa [hb0] using hwa
        omega
      · have hwa := H8_minWeight a ha ha0
        have hwb := H8_minWeight b hb hb0
        omega
  · by_cases hx1 : x = allOnes8
    · subst hx1
      let a' := a + allOnes8
      let b' := b + allOnes8
      let c' := a + b + allOnes8
      have ha' : a' ∈ H8 := H8.add_mem ha allOnes8_mem_H8
      have hb' : b' ∈ H8 := H8.add_mem hb allOnes8_mem_H8
      have hc' : c' ∈ H8 := H8.add_mem (H8.add_mem ha hb) allOnes8_mem_H8
      have hsum : a' + b' + c' = allOnes8 := by
        dsimp [a', b', c']
        funext j
        have h2 : ∀ z : F₂, z + z = 0 := fun z => by
          rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
        calc
          a j + allOnes8 j + (b j + allOnes8 j) + (a j + b j + allOnes8 j)
              = (a j + a j) + (b j + b j) + (allOnes8 j + allOnes8 j) + allOnes8 j := by ring
          _ = allOnes8 j := by rw [h2 (a j), h2 (b j), h2 (allOnes8 j)]; simp
      by_cases ha'0 : a' = 0
      · by_cases hb'0 : b' = 0
        · have hc'1 : c' = allOnes8 := by simpa [ha'0, hb'0] using hsum
          have hwc' : hammingWeight c' = 8 := by rw [hc'1, hammingWeight_allOnes8]
          change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
          omega
        · by_cases hc'0 : c' = 0
          · have hb'1 : b' = allOnes8 := by simpa [ha'0, hc'0] using hsum
            have hwb' : hammingWeight b' = 8 := by rw [hb'1, hammingWeight_allOnes8]
            change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
            omega
          · have hwb' := H8_minWeight b' hb' hb'0
            have hwc' := H8_minWeight c' hc' hc'0
            change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
            omega
      · by_cases hb'0 : b' = 0
        · by_cases hc'0 : c' = 0
          · have ha'1 : a' = allOnes8 := by simpa [hb'0, hc'0] using hsum
            have hwa' : hammingWeight a' = 8 := by rw [ha'1, hammingWeight_allOnes8]
            change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
            omega
          · have hwa' := H8_minWeight a' ha' ha'0
            have hwc' := H8_minWeight c' hc' hc'0
            change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
            omega
        · have hwa' := H8_minWeight a' ha' ha'0
          have hwb' := H8_minWeight b' hb' hb'0
          change hammingWeight a' + hammingWeight b' + hammingWeight c' ≥ 8
          omega
    · have hxNotH8 : x ∉ H8 := by
        intro hxH8
        have hmem : x ∈ Submodule.span F₂ {allOnes8} := by
          rw [← H8_inf_H8Twin_eq_span_allOnes8]
          exact ⟨hxH8, hx⟩
        rw [Submodule.mem_span_singleton] at hmem
        rcases hmem with ⟨c, hc⟩
        rcases f2_eq_zero_or_one c with rfl | rfl
        · exact hx0 (by simpa using hc.symm)
        · exact hx1 (by simpa using hc.symm)
      have hne1 : a + x ≠ 0 := by
        intro h
        rw [add_eq_zero_iff_eq_f2] at h
        exact hxNotH8 (h ▸ ha)
      have hne2 : b + x ≠ 0 := by
        intro h
        rw [add_eq_zero_iff_eq_f2] at h
        exact hxNotH8 (h ▸ hb)
      have hne3 : a + b + x ≠ 0 := by
        intro h
        rw [add_eq_zero_iff_eq_f2] at h
        exact hxNotH8 (h ▸ H8.add_mem ha hb)
      have hev := turynBlockWord_block_even_weight ha hb hx
      dsimp [turynBlockWord] at hev
      rw [block0_concat3, block1_concat3, block2_concat3] at hev
      have hw1 : 2 ≤ hammingWeight (a + x) := even_pos_ge_two hev.1 (hammingWeight_pos hne1)
      have hw2 : 2 ≤ hammingWeight (b + x) := even_pos_ge_two hev.2.1 (hammingWeight_pos hne2)
      have hw3 : 2 ≤ hammingWeight (a + b + x) := even_pos_ge_two hev.2.2 (hammingWeight_pos hne3)
      rw [hwt] at h4
      rcases h4 with ⟨k, hk⟩
      omega

theorem turynGolaySubmodule_exists_weight_eight :
    ∃ w ∈ turynGolaySubmodule, hammingWeight w = 8 := by
  refine ⟨turynBlockWord (h8Basis 1) 0 0, ?_, ?_⟩
  · exact (mem_turynGolaySubmodule_iff _).mpr
      ⟨h8Basis 1, ⟨Pi.single 1 1, by decide⟩, 0, H8.zero_mem, 0, H8Twin.zero_mem, rfl⟩
  · decide

/-! ### Explicit Coordinate Permutation `turynPerm` & Isomorphism to `ExtendedBinaryGolay` -/

/-- Explicit forward permutation `0..23 ↦ O₀ ++ O₁ ++ O₂` identifying Turyn coordinates with
`ExtendedBinaryGolay`. -/
def turynPermFun (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0 => 0
  | 1 => 3
  | 2 => 7
  | 3 => 8
  | 4 => 12
  | 5 => 17
  | 6 => 23
  | 7 => 19
  | 8 => 1
  | 9 => 11
  | 10 => 14
  | 11 => 21
  | 12 => 13
  | 13 => 16
  | 14 => 20
  | 15 => 4
  | 16 => 2
  | 17 => 18
  | 18 => 5
  | 19 => 6
  | 20 => 9
  | 21 => 15
  | 22 => 22
  | _ => 10

/-- Explicit inverse permutation of `turynPermFun`. -/
def turynPermInvFun (i : Fin 24) : Fin 24 :=
  match i.val with
  | 0 => 0
  | 1 => 8
  | 2 => 16
  | 3 => 1
  | 4 => 15
  | 5 => 18
  | 6 => 19
  | 7 => 2
  | 8 => 3
  | 9 => 20
  | 10 => 23
  | 11 => 9
  | 12 => 4
  | 13 => 12
  | 14 => 10
  | 15 => 21
  | 16 => 13
  | 17 => 5
  | 18 => 17
  | 19 => 7
  | 20 => 14
  | 21 => 11
  | 22 => 22
  | _ => 6

/-- Explicit verified coordinate permutation `Equiv.Perm (Fin 24)` sending the three Turyn
8-bit blocks to three disjoint octads in `ExtendedBinaryGolay.codeSubmodule`. -/
def turynPerm : Equiv.Perm (Fin 24) where
  toFun := turynPermFun
  invFun := turynPermInvFun
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Coordinate permutation action on `Word24` (`(σ • w) i = w (σ⁻¹ i)`). -/
def permuteWord (σ : Equiv.Perm (Fin 24)) (w : Word24) : Word24 :=
  fun i => w (σ.symm i)

/-- Coordinate permutation as a linear automorphism of `Word24`. -/
def permuteWordLinear (σ : Equiv.Perm (Fin 24)) : Word24 ≃ₗ[F₂] Word24 where
  toFun := permuteWord σ
  invFun := permuteWord σ.symm
  left_inv w := by funext i; simp [permuteWord]
  right_inv w := by funext i; simp [permuteWord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hammingWeight_permuteWord (σ : Equiv.Perm (Fin 24)) (w : Word24) :
    hammingWeight (permuteWord σ w) = hammingWeight w := by
  dsimp [hammingWeight, permuteWord]
  refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
  · intro i₁ _ i₂ _ h
    exact σ.symm.injective h
  · intro j hj
    refine ⟨σ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simpa using (Finset.mem_filter.mp hj).2

theorem dot_permuteWord (σ : Equiv.Perm (Fin 24)) (u v : Word24) :
    dot (permuteWord σ u) (permuteWord σ v) = dot u v := by
  dsimp [dot, permuteWord]
  exact Equiv.sum_comp σ.symm (fun i => u i * v i)

/-- Explicit `ExtendedBinaryGolay.Message` witnesses for the 12 Turyn basis codewords. -/
def turynToGolayMsg (k : Fin 12) : Msg12 :=
  match k.val with
  | 0 => ![1, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1]
  | 1 => ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]
  | 2 => ![0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1]
  | 3 => ![0, 0, 0, 1, 0, 1, 1, 0, 1, 0, 0, 0]
  | 4 => ![0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1]
  | 5 => ![0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 1]
  | 6 => ![0, 0, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1]
  | 7 => ![0, 0, 0, 0, 1, 0, 0, 0, 1, 1, 1, 0]
  | 8 => ![1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0]
  | 9 => ![0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1]
  | 10 => ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1]
  | _ => ![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 1]

private theorem permuteWord_turynBasis_eq_encode (k : Fin 12) :
    permuteWord turynPerm (turynEncode (basisMessage k)) =
      ExtendedBinaryGolay.encode (turynToGolayMsg k) := by
  fin_cases k <;> decide +kernel

private theorem turynBasis_mem_codeSubmodule (k : Fin 12) :
    permuteWord turynPerm (turynEncode (basisMessage k)) ∈ ExtendedBinaryGolay.codeSubmodule := by
  rw [permuteWord_turynBasis_eq_encode k]
  exact ⟨turynToGolayMsg k, rfl⟩

theorem map_turynPerm_turynGolaySubmodule :
    Submodule.map (permuteWordLinear turynPerm).toLinearMap turynGolaySubmodule =
      ExtendedBinaryGolay.codeSubmodule := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro y ⟨w, ⟨m, rfl⟩, rfl⟩
    have hm : turynEncodeLinear m = ∑ k : Fin 12, m k • turynEncodeLinear (basisMessage k) := by
      calc
        turynEncodeLinear m = turynEncodeLinear (∑ k : Fin 12, m k • basisMessage k) := by
          rw [← message_decomp m]
        _ = ∑ k : Fin 12, m k • turynEncodeLinear (basisMessage k) := by
          simp [map_sum, map_smul]
    change permuteWordLinear turynPerm (turynEncodeLinear m) ∈ ExtendedBinaryGolay.codeSubmodule
    rw [hm, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (turynBasis_mem_codeSubmodule k)
  · rw [LinearEquiv.finrank_map_eq, finrank_turynGolaySubmodule,
      ExtendedBinaryGolay.finrank_codeSubmodule]

/-- Linear isomorphism between the Turyn `3 × 8 = 24` Golay code and
`ExtendedBinaryGolay.codeSubmodule` induced by `turynPerm`. -/
def turynEquivExtendedGolay :
    turynGolaySubmodule ≃ₗ[F₂] ExtendedBinaryGolay.codeSubmodule where
  toFun w :=
    ⟨permuteWord turynPerm w.1, by
      rw [← map_turynPerm_turynGolaySubmodule]
      exact ⟨w.1, w.2, rfl⟩⟩
  invFun c :=
    ⟨permuteWord turynPerm.symm c.1, by
      let cw : Word24 := c.1
      have hc : cw ∈ ExtendedBinaryGolay.codeSubmodule := c.2
      rw [← map_turynPerm_turynGolaySubmodule] at hc
      rcases hc with ⟨w, hw, hweq⟩
      have hweq' : permuteWord turynPerm w = cw := hweq
      have hback : permuteWord turynPerm.symm cw = w := by
        calc
          permuteWord turynPerm.symm cw
              = permuteWord turynPerm.symm (permuteWord turynPerm w) :=
                congrArg (permuteWord turynPerm.symm) hweq'.symm
          _ = w := by funext i; simp [permuteWord]
      change permuteWord turynPerm.symm cw ∈ turynGolaySubmodule
      rw [hback]
      exact hw⟩
  left_inv w := by
    ext i
    simp [permuteWord]
  right_inv c := by
    ext i
    simp [permuteWord]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mem_codeSubmodule_iff_mem_turyn (w : Word24) :
    w ∈ ExtendedBinaryGolay.codeSubmodule ↔
      permuteWord turynPerm.symm w ∈ turynGolaySubmodule := by
  constructor
  · intro hw
    exact (turynEquivExtendedGolay.symm ⟨w, hw⟩).2
  · intro hw
    have h : permuteWord turynPerm (permuteWord turynPerm.symm w) ∈
        ExtendedBinaryGolay.codeSubmodule :=
      (turynEquivExtendedGolay ⟨permuteWord turynPerm.symm w, hw⟩).2
    have hinv : permuteWord turynPerm (permuteWord turynPerm.symm w) = w := by
      funext i
      simp [permuteWord]
    rwa [hinv] at h

/-- Algebraic minimum weight `≥ 8` on `ExtendedBinaryGolay.codeSubmodule` transferred directly
from `turynGolaySubmodule_minWeight` via `turynPerm` (zero 4096-word enumeration). -/
theorem codeSubmodule_minWeight :
    ∀ w ∈ ExtendedBinaryGolay.codeSubmodule, w ≠ 0 → 8 ≤ hammingWeight w := by
  intro w hw hne
  have hwt : hammingWeight w = hammingWeight (permuteWord turynPerm.symm w) :=
    (hammingWeight_permuteWord turynPerm.symm w).symm
  have hne' : permuteWord turynPerm.symm w ≠ 0 := by
    intro h0
    apply hne
    funext i
    have h1 := congrFun h0 (turynPerm.symm i)
    simpa [permuteWord] using h1
  rw [hwt]
  exact turynGolaySubmodule_minWeight _ ((mem_codeSubmodule_iff_mem_turyn w).mp hw) hne'

/-! ### Frame Octads for `3 × √2 E₈ ↪ Λ₂₄` (M2 Interface) -/

theorem concat3_allOnes8_block0_mem : concat3 allOnes8 0 0 ∈ turynGolaySubmodule := by
  refine (mem_turynGolaySubmodule_iff _).mpr
    ⟨0, H8.zero_mem, allOnes8, allOnes8_mem_H8, allOnes8, allOnes8_mem_H8Twin, ?_⟩
  dsimp [turynBlockWord]
  have h2 : allOnes8 + allOnes8 = 0 := by
    funext j
    change (1 : F₂) + 1 = 0
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  rw [zero_add, h2]

theorem concat3_allOnes8_block1_mem : concat3 0 allOnes8 0 ∈ turynGolaySubmodule := by
  refine (mem_turynGolaySubmodule_iff _).mpr
    ⟨allOnes8, allOnes8_mem_H8, 0, H8.zero_mem, allOnes8, allOnes8_mem_H8Twin, ?_⟩
  dsimp [turynBlockWord]
  have h2 : allOnes8 + allOnes8 = 0 := by
    funext j
    change (1 : F₂) + 1 = 0
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  rw [zero_add, add_zero, h2]

theorem concat3_allOnes8_block2_mem : concat3 0 0 allOnes8 ∈ turynGolaySubmodule := by
  refine (mem_turynGolaySubmodule_iff _).mpr
    ⟨allOnes8, allOnes8_mem_H8, allOnes8, allOnes8_mem_H8, allOnes8, allOnes8_mem_H8Twin, ?_⟩
  dsimp [turynBlockWord]
  have h2 : allOnes8 + allOnes8 = 0 := by
    funext j
    change (1 : F₂) + 1 = 0
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  rw [h2, zero_add]

/-- First Turyn frame octad `O₀` inside `ExtendedBinaryGolay.codeSubmodule`. -/
def frameOctad0 : Word24 := permuteWord turynPerm (concat3 allOnes8 0 0)

/-- Second Turyn frame octad `O₁` inside `ExtendedBinaryGolay.codeSubmodule`. -/
def frameOctad1 : Word24 := permuteWord turynPerm (concat3 0 allOnes8 0)

/-- Third Turyn frame octad `O₂` inside `ExtendedBinaryGolay.codeSubmodule`. -/
def frameOctad2 : Word24 := permuteWord turynPerm (concat3 0 0 allOnes8)

theorem frameOctad0_mem_codeSubmodule : frameOctad0 ∈ ExtendedBinaryGolay.codeSubmodule :=
  (turynEquivExtendedGolay ⟨concat3 allOnes8 0 0, concat3_allOnes8_block0_mem⟩).2

theorem frameOctad1_mem_codeSubmodule : frameOctad1 ∈ ExtendedBinaryGolay.codeSubmodule :=
  (turynEquivExtendedGolay ⟨concat3 0 allOnes8 0, concat3_allOnes8_block1_mem⟩).2

theorem frameOctad2_mem_codeSubmodule : frameOctad2 ∈ ExtendedBinaryGolay.codeSubmodule :=
  (turynEquivExtendedGolay ⟨concat3 0 0 allOnes8, concat3_allOnes8_block2_mem⟩).2

theorem frameOctad0_weight : hammingWeight frameOctad0 = 8 := by
  rw [frameOctad0, hammingWeight_permuteWord, hammingWeight_concat3,
    hammingWeight_allOnes8]
  simp [hammingWeight]

theorem frameOctad1_weight : hammingWeight frameOctad1 = 8 := by
  rw [frameOctad1, hammingWeight_permuteWord, hammingWeight_concat3,
    hammingWeight_allOnes8]
  simp [hammingWeight]

theorem frameOctad2_weight : hammingWeight frameOctad2 = 8 := by
  rw [frameOctad2, hammingWeight_permuteWord, hammingWeight_concat3,
    hammingWeight_allOnes8]
  simp [hammingWeight]

theorem frameOctad0_mul_frameOctad1 : frameOctad0 * frameOctad1 = 0 := by
  decide

theorem frameOctad0_mul_frameOctad2 : frameOctad0 * frameOctad2 = 0 := by
  decide

theorem frameOctad1_mul_frameOctad2 : frameOctad1 * frameOctad2 = 0 := by
  decide

theorem frameOctad0_add_frameOctad1_add_frameOctad2 :
    frameOctad0 + frameOctad1 + frameOctad2 = (1 : Word24) := by
  decide

end TurynGolay

/-! ## Section 3: Golay Syndrome Map, Quotient Equivalence, and Splitting -/

section SyndromeQuotientSplitting

/-- The 12-bit Golay syndrome map `w ↦ (dot (basisWord i) w)_{i : Fin 12}`. -/
def golaySyndromeMap : Word24 →ₗ[F₂] Msg12 where
  toFun w i := dot (basisWord i) w
  map_add' u v := by
    ext i
    simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    ext i
    simp [dot_smul_right]

theorem ker_golaySyndromeMap :
    LinearMap.ker golaySyndromeMap = ExtendedBinaryGolay.codeSubmodule := by
  rw [ExtendedBinaryGolay.codeSubmodule_selfDual]
  apply le_antisymm
  · intro w hw
    rw [LinearMap.mem_ker] at hw
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    rcases hu with ⟨m, rfl⟩
    have hm : encodeLinear m = ∑ i : Fin 12, m i • basisWord i := by
      change encode m = ∑ i : Fin 12, m i • basisWord i
      conv_lhs => rw [message_decomp m]
      rw [encode_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact encode_smul (m i) (basisMessage i)
    change dot (encodeLinear m) w = 0
    rw [hm, dot_sum_left]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [dot_smul_left]
    have hi : dot (basisWord i) w = 0 := congrFun hw i
    rw [hi, mul_zero]
  · intro w hw
    rw [LinearMap.mem_ker]
    rw [LinearMap.BilinForm.mem_orthogonal_iff] at hw
    ext i
    have hmem : basisWord i ∈ ExtendedBinaryGolay.codeSubmodule := ⟨basisMessage i, rfl⟩
    exact hw (basisWord i) hmem

/-- Public `12 × 12` lower-triangular generator prefix matrix for `ExtendedBinaryGolay`. -/
def golayPrefixMatrix : Matrix (Fin 12) (Fin 12) F₂ :=
  fun j i => generatorCoefficient (j.val + 23 - i.val)

theorem golayPrefixMatrix_lowerTriangular :
    Matrix.BlockTriangular golayPrefixMatrix ⇑OrderDual.toDual := by
  intro i j hij
  change i < j at hij
  apply generatorCoefficient_zero_of_range <;> omega

theorem golayPrefixMatrix_det_ne_zero : golayPrefixMatrix.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular golayPrefixMatrix golayPrefixMatrix_lowerTriangular]
  decide

theorem golayPrefixMatrixTranspose_isUnit : IsUnit golayPrefixMatrixᵀ.det := by
  rw [Matrix.det_transpose]
  exact isUnit_iff_ne_zero.mpr golayPrefixMatrix_det_ne_zero

/-- Embed a 12-bit vector into the first 12 coordinates of `Word24`. -/
def embedPrefix12 : Msg12 →ₗ[F₂] Word24 where
  toFun v k := if h : k.val < 12 then v ⟨k.val, h⟩ else 0
  map_add' u v := by
    ext k
    by_cases hk : k.val < 12 <;> simp [hk]
  map_smul' a u := by
    ext k
    by_cases hk : k.val < 12 <;> simp [hk]

private theorem basisWord_prefix_eq (i j : Fin 12) :
    basisWord i ⟨j.val, by omega⟩ = golayPrefixMatrix j i := by
  have hj23 : j.val < 23 := by omega
  change encode (basisMessage i) ⟨j.val, by omega⟩ = _
  simp only [encode, hj23, ↓reduceDIte, cyclicGolayWord, basisMessage]
  rw [Finset.sum_eq_single i]
  · simp [golayPrefixMatrix]
  · intro b _ hbi
    simp [Ne.symm hbi]
  · simp

private theorem golaySyndromeMap_embedPrefix12 (v : Msg12) :
    golaySyndromeMap (embedPrefix12 v) = golayPrefixMatrixᵀ.mulVec v := by
  ext i
  change dot (basisWord i) (embedPrefix12 v) = (golayPrefixMatrixᵀ.mulVec v) i
  dsimp [dot, Matrix.mulVec, dotProduct]
  let f : Fin 24 → F₂ := fun k => basisWord i k * embedPrefix12 v k
  have hsplit : (∑ k : Fin 24, f k) =
      (∑ j : Fin 12, f ⟨j.val, by omega⟩) + ∑ j : Fin 12, f ⟨12 + j.val, by omega⟩ :=
    Fin.sum_univ_add (fun k : Fin (12 + 12) => f ⟨k.val, k.isLt⟩)
  have htail : (∑ j : Fin 12, f ⟨12 + j.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hn12 : ¬ (12 + j.val < 12) := by omega
    simp [f, embedPrefix12, hn12]
  change ∑ k : Fin 24, f k = ∑ j : Fin 12, golayPrefixMatrixᵀ i j * v j
  rw [hsplit, htail, add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj12 : j.val < 12 := j.isLt
  dsimp [f, embedPrefix12]
  simp only [hj12, ↓reduceIte]
  rw [basisWord_prefix_eq i j]

/-- Explicit linear right inverse to `golaySyndromeMap` supported on the first 12 bits. -/
noncomputable def syndromeSection : Msg12 →ₗ[F₂] Word24 :=
  embedPrefix12.comp (Matrix.mulVecLin golayPrefixMatrixᵀ⁻¹)

theorem golaySyndromeMap_comp_syndromeSection :
    golaySyndromeMap.comp syndromeSection = LinearMap.id := by
  apply LinearMap.ext
  intro s
  funext i
  change golaySyndromeMap (embedPrefix12 (golayPrefixMatrixᵀ⁻¹.mulVec s)) i = s i
  rw [golaySyndromeMap_embedPrefix12, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ golayPrefixMatrixTranspose_isUnit, Matrix.one_mulVec]

@[simp]
private theorem golaySyndromeMap_syndromeSection (s : Msg12) :
    golaySyndromeMap (syndromeSection s) = s :=
  LinearMap.congr_fun golaySyndromeMap_comp_syndromeSection s

theorem golaySyndromeMap_surjective : Function.Surjective golaySyndromeMap :=
  fun s => ⟨syndromeSection s, golaySyndromeMap_syndromeSection s⟩

/-- Canonical quotient isomorphism `(Word24 ⧸ codeSubmodule) ≃ₗ[F₂] Message`. -/
noncomputable def golaySyndromeQuotEquiv :
    (Word24 ⧸ ExtendedBinaryGolay.codeSubmodule) ≃ₗ[F₂] Msg12 :=
  (Submodule.quotEquivOfEq ExtendedBinaryGolay.codeSubmodule
    (LinearMap.ker golaySyndromeMap) ker_golaySyndromeMap.symm).trans
    (LinearMap.quotKerEquivOfSurjective golaySyndromeMap golaySyndromeMap_surjective)

@[simp]
theorem golaySyndromeQuotEquiv_mk (w : Word24) :
    golaySyndromeQuotEquiv (Submodule.Quotient.mk w) = golaySyndromeMap w :=
  rfl

/-- Direct-sum splitting `Word24 ≃ₗ[F₂] codeSubmodule × Message` via `syndromeSection`. -/
noncomputable def word24SyndromeSplitting :
    Word24 ≃ₗ[F₂] ExtendedBinaryGolay.codeSubmodule × Msg12 where
  toFun w :=
    (⟨w - syndromeSection (golaySyndromeMap w), by
      rw [← ker_golaySyndromeMap, LinearMap.mem_ker, map_sub,
        golaySyndromeMap_syndromeSection, sub_self]⟩,
      golaySyndromeMap w)
  map_add' u v := by
    ext <;> simp [map_add, sub_add_sub_comm]
  map_smul' a u := by
    ext <;> simp [map_smul, smul_sub]
  invFun p := p.1.1 + syndromeSection p.2
  left_inv w := sub_add_cancel w (syndromeSection (golaySyndromeMap w))
  right_inv p := by
    have hker : golaySyndromeMap p.1.1 = 0 := by
      rw [← LinearMap.mem_ker, ker_golaySyndromeMap]
      exact p.1.2
    ext
    · simp [map_add, hker]
    · simp [map_add, hker]

/-- Over `F₂`, `codeSubmodule` equals its own orthogonal complement (`𝒢₂₄ = 𝒢₂₄^⊥`), so
`𝒢₂₄ ⊔ 𝒢₂₄^⊥ = 𝒢₂₄ ≠ Word24`; syndrome splitting requires a section such as `syndromeSection`. -/
theorem golay_selfDual_complement_obstruction :
    ExtendedBinaryGolay.codeSubmodule ⊔
        ExtendedBinaryGolay.dotBilin.orthogonal ExtendedBinaryGolay.codeSubmodule =
      ExtendedBinaryGolay.codeSubmodule ∧
      Module.finrank F₂ ExtendedBinaryGolay.codeSubmodule = 12 := by
  refine ⟨?_, ExtendedBinaryGolay.finrank_codeSubmodule⟩
  rw [← ExtendedBinaryGolay.codeSubmodule_selfDual]
  exact sup_idem _

/-- Any nonzero error of Hamming weight at most `7` has a nonzero Golay syndrome. -/
theorem golaySyndromeMap_ne_zero_of_weight_le_seven {e : Word24}
    (hne : e ≠ 0) (hwt : hammingWeight e ≤ 7) :
    golaySyndromeMap e ≠ 0 := by
  intro hs
  have he : e ∈ ExtendedBinaryGolay.codeSubmodule := by
    rw [← ker_golaySyndromeMap, LinearMap.mem_ker]
    exact hs
  have h8 := codeSubmodule_minWeight e he hne
  exact absurd (h8.trans hwt) (by decide)

/-- Distinct errors of Hamming weight at most `3` have distinct Golay syndromes. -/
theorem golaySyndromeMap_inj_on_weight_le_three {e₁ e₂ : Word24}
    (h1 : hammingWeight e₁ ≤ 3) (h2 : hammingWeight e₂ ≤ 3) (hne : e₁ ≠ e₂) :
    golaySyndromeMap e₁ ≠ golaySyndromeMap e₂ := by
  intro heq
  have hdiff : golaySyndromeMap (e₁ - e₂) = 0 := by
    rw [map_sub, heq, sub_self]
  have hmem : e₁ - e₂ ∈ ExtendedBinaryGolay.codeSubmodule := by
    rw [← ker_golaySyndromeMap, LinearMap.mem_ker]
    exact hdiff
  have hne_diff : e₁ - e₂ ≠ 0 := sub_ne_zero.mpr hne
  have h8 := codeSubmodule_minWeight (e₁ - e₂) hmem hne_diff
  have hadd : e₁ - e₂ = e₁ + e₂ := by
    funext i
    have h2 : e₂ i + e₂ i = 0 := by
      rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
    change e₁ i - e₂ i = e₁ i + e₂ i
    rw [sub_eq_add_neg]
    congr 1
    exact neg_eq_iff_add_eq_zero.mpr h2
  have hle : hammingWeight (e₁ + e₂) ≤ hammingWeight e₁ + hammingWeight e₂ := by
    dsimp [hammingWeight]
    have hsub : (Finset.univ.filter fun i => (e₁ + e₂) i ≠ 0) ⊆
        (Finset.univ.filter fun i => e₁ i ≠ 0) ∪
          (Finset.univ.filter fun i => e₂ i ≠ 0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
      by_contra h
      push Not at h
      apply hi
      change e₁ i + e₂ i = 0
      rw [h.1, h.2, add_zero]
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [hadd] at h8
  exact absurd ((h8.trans hle).trans (Nat.add_le_add h1 h2)) (by decide)

end SyndromeQuotientSplitting

/-! ## Section 4: 24-Bit Register Syndrome Projectors in `BitwordCliffordPeirceAlgebra` -/

section BitwordSyndromeProjectors

private lemma fin2_cases (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-- Convert a 24-bit register word `Fin 24 → Fin 2` to `Word24 = Fin 24 → F₂`. -/
def word24OfReg (u : Fin 24 → Fin 2) : Word24 :=
  fun k => if u k = 0 then 0 else 1

/-- Convert a binary `Word24` to a 24-bit register word `Fin 24 → Fin 2`. -/
def regOfWord24 (w : Word24) : Fin 24 → Fin 2 :=
  fun k => if w k = 0 then 0 else 1

theorem regOfWord24_word24OfReg (u : Fin 24 → Fin 2) :
    regOfWord24 (word24OfReg u) = u := by
  funext k
  rcases fin2_cases (u k) with h | h <;> simp [regOfWord24, word24OfReg, h]

theorem word24OfReg_regOfWord24 (w : Word24) :
    word24OfReg (regOfWord24 w) = w := by
  funext k
  rcases f2_eq_zero_or_one (w k) with h0 | h1
  · simp [word24OfReg, regOfWord24, h0]
  · simp [word24OfReg, regOfWord24, h1]

/-- Equivalence between the 24-bit register carrier and `Word24`. -/
def word24RegEquiv : (Fin 24 → Fin 2) ≃ Word24 where
  toFun := word24OfReg
  invFun := regOfWord24
  left_inv := regOfWord24_word24OfReg
  right_inv := word24OfReg_regOfWord24

/-- Single-bit projector (`bitProj0` or `bitProj1`) at coordinate `k : Fin N` for bit `b : Fin 2`. -/
def bitProjAt {N : ℕ} (k : Fin N) (b : Fin 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  if b = 0 then bitProj0 k else bitProj1 k

theorem bitProjAt_eq_diagonal {N : ℕ} (k : Fin N) (b : Fin 2) :
    bitProjAt k b = Matrix.diagonal (fun u : Fin N → Fin 2 => if u k = b then (1 : ℝ) else 0) := by
  ext u v
  by_cases huv : u = v
  · subst huv
    fin_cases b
    · rcases fin2_cases (u k) with hu | hu <;>
        simp [bitProjAt, bitProj0, bitOp, bitP0, hu]
    · rcases fin2_cases (u k) with hu | hu <;>
        simp [bitProjAt, bitProj1, bitOp, bitP1, hu]
  · have hne_diag : Matrix.diagonal (fun u : Fin N → Fin 2 => if u k = b then (1 : ℝ) else 0) u v = 0 :=
      Matrix.diagonal_apply_ne _ huv
    rw [hne_diag]
    by_cases hrest : ∀ j : Fin N, j ≠ k → u j = v j
    · have hk : u k ≠ v k := by
        intro heq
        apply huv
        funext j
        by_cases hj : j = k
        · subst hj; exact heq
        · exact hrest j hj
      fin_cases b
      · dsimp [bitProjAt, bitProj0, bitOp]
        rw [show (if ∀ j : Fin N, j ≠ k → u j = v j then bitP0 (u k) (v k) else 0) =
            bitP0 (u k) (v k) from by split_ifs; rfl]
        rcases fin2_cases (u k) with h1 | h1 <;> rcases fin2_cases (v k) with h2 | h2 <;>
          simp_all [bitP0]
      · dsimp [bitProjAt, bitProj1, bitOp]
        rw [show (if ∀ j : Fin N, j ≠ k → u j = v j then bitP1 (u k) (v k) else 0) =
            bitP1 (u k) (v k) from by split_ifs; rfl]
        rcases fin2_cases (u k) with h1 | h1 <;> rcases fin2_cases (v k) with h2 | h2 <;>
          simp_all [bitP1]
    · fin_cases b <;> simp [bitProjAt, bitProj0, bitProj1, bitOp, hrest]

/-- Rank-1 computational-basis word projector built as the ordered product of single-bit Peirce
projectors `bitProj0` / `bitProj1`. -/
def wordProj {N : ℕ} (w : Fin N → Fin 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℝ :=
  ((List.finRange N).map fun k => bitProjAt k (w k)).prod

private theorem list_prod_bitProjAt_eq_diagonal {N : ℕ} (w : Fin N → Fin 2) (ks : List (Fin N)) :
    (ks.map fun k => bitProjAt k (w k)).prod =
      Matrix.diagonal (fun u : Fin N → Fin 2 => if ∀ k ∈ ks, u k = w k then (1 : ℝ) else 0) := by
  induction ks with
  | nil =>
      rw [List.map_nil, List.prod_nil]
      ext u v
      by_cases huv : u = v
      · subst huv; simp
      · simp [huv]
  | cons k ks ih =>
      rw [List.map_cons, List.prod_cons, ih, bitProjAt_eq_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext u
      by_cases hk : u k = w k <;> simp [hk]

theorem wordProj_eq_diagonal {N : ℕ} (w : Fin N → Fin 2) :
    wordProj w = Matrix.diagonal (fun u : Fin N → Fin 2 => if u = w then (1 : ℝ) else 0) := by
  dsimp [wordProj]
  rw [list_prod_bitProjAt_eq_diagonal]
  congr 1
  funext u
  have hiff : (∀ k ∈ List.finRange N, u k = w k) ↔ u = w := by
    constructor
    · intro h
      funext k
      exact h k (List.mem_finRange k)
    · intro h k _
      exact congrFun h k
  by_cases hu : u = w
  · subst hu
    simp [List.mem_finRange]
  · have hnot : ¬ ∀ k ∈ List.finRange N, u k = w k :=
      fun h => hu (funext fun k => h k (List.mem_finRange k))
    simp only [hu, hnot, ↓reduceIte]

theorem bitProj0_mul_wordProj {N : ℕ} (k : Fin N) (w : Fin N → Fin 2) :
    bitProj0 k * wordProj w = if w k = 0 then wordProj w else 0 := by
  have hb0 : bitProj0 k = bitProjAt k 0 := by simp [bitProjAt]
  rw [hb0, bitProjAt_eq_diagonal, wordProj_eq_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hwk : w k = 0
  · simp only [hwk, ↓reduceIte]
    congr 1
    funext u
    by_cases hu : u = w
    · subst hu; simp [hwk]
    · simp [hu]
  · simp only [hwk, ↓reduceIte]
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = w
      · subst hu; simp [hwk]
      · simp [hu]
    · simp [huv]

theorem bitProj1_mul_wordProj {N : ℕ} (k : Fin N) (w : Fin N → Fin 2) :
    bitProj1 k * wordProj w = if w k = 1 then wordProj w else 0 := by
  have hb1 : bitProj1 k = bitProjAt k 1 := by simp [bitProjAt]
  rw [hb1, bitProjAt_eq_diagonal, wordProj_eq_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases hwk : w k = 1
  · simp only [hwk, ↓reduceIte]
    congr 1
    funext u
    by_cases hu : u = w
    · subst hu; simp [hwk]
    · simp [hu]
  · simp only [hwk, ↓reduceIte]
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hu : u = w
      · subst hu; simp [hwk]
      · simp [hu]
    · simp [huv]

/-- FP32 `1 + 23 = 24` mantissa-bit factorization of `wordProj w` into `phaseRegisterOp` (sign bit
`0`) and ordered `payloadRegisterOp` (23 significand bits). -/
theorem wordProj_fp32_decomp (w : Fin 24 → Fin 2) :
    wordProj w =
      (if w 0 = 0 then phaseRegisterOp (N := 23) bitP0 else phaseRegisterOp (N := 23) bitP1) *
        ((List.finRange 23).map fun k =>
          if w k.succ = 0 then payloadRegisterOp (N := 23) k bitP0
          else payloadRegisterOp (N := 23) k bitP1).prod := by
  dsimp [wordProj]
  have hrange : List.finRange 24 = 0 :: (List.finRange 23).map Fin.succ := by
    decide
  rw [hrange, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- Orthogonal projector onto the coset of `Word24` having Golay syndrome `s : Message`. -/
def syndromeProj (s : Msg12) :
    Matrix (Fin 24 → Fin 2) (Fin 24 → Fin 2) ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin 24 → Fin 2 => golaySyndromeMap (word24OfReg w) = s),
    wordProj w

/-- Orthogonal projector onto the extended binary Golay code subspace (`s = 0`). -/
def golayCodeProj : Matrix (Fin 24 → Fin 2) (Fin 24 → Fin 2) ℝ :=
  syndromeProj 0

theorem syndromeProj_eq_diagonal (s : Msg12) :
    syndromeProj s =
      Matrix.diagonal (fun u : Fin 24 → Fin 2 =>
        if golaySyndromeMap (word24OfReg u) = s then (1 : ℝ) else 0) := by
  ext u v
  dsimp [syndromeProj]
  rw [Matrix.sum_apply]
  simp only [wordProj_eq_diagonal]
  by_cases huv : u = v
  · subst huv
    by_cases hs : golaySyndromeMap (word24OfReg u) = s
    · rw [Finset.sum_eq_single_of_mem u]
      · simp [hs]
      · simp [hs]
      · intro w _ hwu
        simp [Ne.symm hwu]
    · simp only [hs, ↓reduceIte, Matrix.diagonal_apply_eq]
      refine Finset.sum_eq_zero fun w hw => ?_
      have hwu : u ≠ w := by
        intro heq
        subst heq
        exact hs (Finset.mem_filter.mp hw).2
      simp [hwu]
  · rw [Matrix.diagonal_apply_ne _ huv]
    refine Finset.sum_eq_zero fun w _ => ?_
    simp [Matrix.diagonal_apply_ne _ huv]

theorem syndromeProj_mul (s t : Msg12) :
    syndromeProj s * syndromeProj t = if s = t then syndromeProj s else 0 := by
  rw [syndromeProj_eq_diagonal s, syndromeProj_eq_diagonal t, Matrix.diagonal_mul_diagonal]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hs : golaySyndromeMap (word24OfReg u) = s <;> simp [hs]
    · simp [huv]
  · simp only [hst, ↓reduceIte]
    ext u v
    by_cases huv : u = v
    · subst huv
      by_cases hs : golaySyndromeMap (word24OfReg u) = s
      · simp [hs, hst]
      · simp [hs]
    · simp [huv]

theorem syndromeProj_sq (s : Msg12) :
    syndromeProj s * syndromeProj s = syndromeProj s := by
  simp [syndromeProj_mul]

theorem syndromeProj_mul_of_ne {s t : Msg12} (hst : s ≠ t) :
    syndromeProj s * syndromeProj t = 0 := by
  simp [syndromeProj_mul, hst]

theorem golayCodeProj_sq : golayCodeProj * golayCodeProj = golayCodeProj :=
  syndromeProj_sq 0

theorem syndromeProj_transpose (s : Msg12) :
    (syndromeProj s)ᵀ = syndromeProj s := by
  rw [syndromeProj_eq_diagonal, Matrix.diagonal_transpose]

theorem sum_syndromeProj_eq_one : ∑ s : Msg12, syndromeProj s = 1 := by
  ext u v
  rw [Matrix.sum_apply]
  simp only [syndromeProj_eq_diagonal]
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (golaySyndromeMap (word24OfReg u))]
    · simp
    · intro s _ hne
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv, Finset.sum_const_zero]

theorem trace_syndromeProj (s : Msg12) :
    Matrix.trace (syndromeProj s) = 4096 := by
  rw [syndromeProj_eq_diagonal, Matrix.trace_diagonal, Finset.sum_boole]
  have hcard :
      (Finset.univ.filter (fun u : Fin 24 → Fin 2 =>
        golaySyndromeMap (word24OfReg u) = s)).card = ExtendedBinaryGolay.code.card := by
    refine Finset.card_bij (fun u _ => word24OfReg u - syndromeSection s) ?_ ?_ ?_
    · intro u hu
      have hsyn : golaySyndromeMap (word24OfReg u) = s := (Finset.mem_filter.mp hu).2
      rw [mem_code_iff_mem_codeSubmodule, ← ker_golaySyndromeMap, LinearMap.mem_ker,
        map_sub, hsyn, golaySyndromeMap_syndromeSection, sub_self]
    · intro u₁ _ u₂ _ heq
      have hreg : word24OfReg u₁ = word24OfReg u₂ := by
        simpa using congrArg (· + syndromeSection s) heq
      exact word24RegEquiv.injective hreg
    · intro c hc
      let u : Fin 24 → Fin 2 := regOfWord24 (c + syndromeSection s)
      refine ⟨u, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hc_ker : golaySyndromeMap c = 0 := by
          rw [← LinearMap.mem_ker, ker_golaySyndromeMap, ← mem_code_iff_mem_codeSubmodule]
          exact hc
        change golaySyndromeMap (word24OfReg (regOfWord24 (c + syndromeSection s))) = s
        rw [word24OfReg_regOfWord24, map_add, hc_ker, zero_add,
          golaySyndromeMap_syndromeSection]
      · change word24OfReg (regOfWord24 (c + syndromeSection s)) - syndromeSection s = c
        rw [word24OfReg_regOfWord24, add_sub_cancel_right]
  rw [hcard, ExtendedBinaryGolay.card_code]
  norm_num

theorem trace_golayCodeProj : Matrix.trace golayCodeProj = 4096 :=
  trace_syndromeProj 0

theorem golayCodeProj_mulVec_single_iff (w : Fin 24 → Fin 2) :
    (word24OfReg w ∈ ExtendedBinaryGolay.codeSubmodule →
      Matrix.mulVec golayCodeProj (Pi.single (M := fun _ => ℝ) w 1) =
        Pi.single (M := fun _ => ℝ) w 1) ∧
    (word24OfReg w ∉ ExtendedBinaryGolay.codeSubmodule →
      Matrix.mulVec golayCodeProj (Pi.single (M := fun _ => ℝ) w 1) = 0) := by
  have hdiag : golayCodeProj =
      Matrix.diagonal (fun u : Fin 24 → Fin 2 =>
        if golaySyndromeMap (word24OfReg u) = 0 then (1 : ℝ) else 0) :=
    syndromeProj_eq_diagonal 0
  constructor
  · intro hw
    have hsyn : golaySyndromeMap (word24OfReg w) = 0 := by
      rw [← ker_golaySyndromeMap, LinearMap.mem_ker] at hw
      exact hw
    ext u
    rw [hdiag, Matrix.mulVec_diagonal]
    by_cases hu : u = w
    · subst hu; simp [hsyn]
    · simp [hu]
  · intro hw
    have hsyn : golaySyndromeMap (word24OfReg w) ≠ 0 := by
      rw [← ker_golaySyndromeMap, LinearMap.mem_ker] at hw
      exact hw
    ext u
    rw [hdiag, Matrix.mulVec_diagonal]
    by_cases hu : u = w
    · subst hu; simp [hsyn]
    · simp [hu]

/-! ### Bit-Flip Syndrome Shift & Single-Bit Error Annihilation -/

/-- Flip coordinate `k` in a 24-bit register word. -/
def flipBitCoord (k : Fin 24) (u : Fin 24 → Fin 2) : Fin 24 → Fin 2 :=
  Function.update u k (if u k = 0 then 1 else 0)

theorem flipBitCoord_involutive (k : Fin 24) (u : Fin 24 → Fin 2) :
    flipBitCoord k (flipBitCoord k u) = u := by
  ext j
  by_cases hj : j = k
  · subst hj
    rcases fin2_cases (u j) with h | h <;> simp [flipBitCoord, h]
  · simp [flipBitCoord, hj]

theorem word24OfReg_flipBitCoord (k : Fin 24) (u : Fin 24 → Fin 2) :
    word24OfReg (flipBitCoord k u) = word24OfReg u + Pi.single k (1 : F₂) := by
  have hchar : (1 : F₂) + 1 = 0 := by
    rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
  funext j
  by_cases hj : j = k
  · subst hj
    rcases fin2_cases (u j) with h | h <;> simp [word24OfReg, flipBitCoord, h, hchar]
  · simp [word24OfReg, flipBitCoord, hj]

theorem bitOp_bitX_apply (k : Fin 24) (u v : Fin 24 → Fin 2) :
    bitOp k bitX u v = if v = flipBitCoord k u then (1 : ℝ) else 0 := by
  by_cases hv : v = flipBitCoord k u
  · subst hv
    have hrest : ∀ j : Fin 24, j ≠ k → u j = flipBitCoord k u j := fun j hj => by
      simp [flipBitCoord, hj]
    dsimp [bitOp]
    rw [show (if ∀ j : Fin 24, j ≠ k → u j = flipBitCoord k u j
        then bitX (u k) (flipBitCoord k u k) else 0) =
        bitX (u k) (flipBitCoord k u k) from by split_ifs; rfl]
    rcases fin2_cases (u k) with h | h <;> simp [flipBitCoord, bitX, h]
  · simp only [hv, ↓reduceIte]
    by_cases hrest : ∀ j : Fin 24, j ≠ k → u j = v j
    · have hvk : v k = u k := by
        rcases fin2_cases (u k) with hu | hu <;> rcases fin2_cases (v k) with hv0 | hv0
        · rw [hu, hv0]
        · exfalso; apply hv; ext j
          by_cases hj : j = k
          · subst hj; simp [flipBitCoord, hu, hv0]
          · simp [flipBitCoord, hj, (hrest j hj).symm]
        · exfalso; apply hv; ext j
          by_cases hj : j = k
          · subst hj; simp [flipBitCoord, hu, hv0]
          · simp [flipBitCoord, hj, (hrest j hj).symm]
        · rw [hu, hv0]
      dsimp [bitOp]
      rw [show (if ∀ j : Fin 24, j ≠ k → u j = v j then bitX (u k) (v k) else 0) =
          bitX (u k) (v k) from by split_ifs; rfl, hvk]
      rcases fin2_cases (u k) with hu | hu <;> simp [bitX, hu]
    · dsimp [bitOp]
      simp [hrest]

theorem bitOp_bitX_mul_diagonal (k : Fin 24) (f : (Fin 24 → Fin 2) → ℝ) :
    bitOp k bitX * Matrix.diagonal f * bitOp k bitX =
      Matrix.diagonal (fun u => f (flipBitCoord k u)) := by
  ext u v
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hsum :
      (∑ w : Fin 24 → Fin 2, bitOp k bitX u w * (Matrix.diagonal f * bitOp k bitX) w v) =
        bitOp k bitX u (flipBitCoord k u) * (Matrix.diagonal f * bitOp k bitX) (flipBitCoord k u) v := by
    rw [Finset.sum_eq_single_of_mem (flipBitCoord k u) (Finset.mem_univ _)]
    intro w _ hw
    simp [bitOp_bitX_apply, hw]
  rw [hsum, Matrix.diagonal_mul]
  have h1 : bitOp k bitX u (flipBitCoord k u) = 1 := by simp [bitOp_bitX_apply]
  rw [h1, one_mul, bitOp_bitX_apply]
  by_cases huv : u = v
  · subst huv
    simp [flipBitCoord_involutive]
  · have hne : v ≠ flipBitCoord k (flipBitCoord k u) := by
      rw [flipBitCoord_involutive]
      exact Ne.symm huv
    simp [hne, huv]

theorem bitOp_bitX_conj_syndromeProj (k : Fin 24) (s : Msg12) :
    bitOp k bitX * syndromeProj s * bitOp k bitX =
      syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) := by
  rw [syndromeProj_eq_diagonal s, syndromeProj_eq_diagonal, bitOp_bitX_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq]
    have h2 : ∀ a : Msg12, a + a = 0 := fun a => by
      funext i
      change a i + a i = 0
      rw [← two_mul, show (2 : F₂) = 0 from CharP.cast_eq_zero F₂ 2, zero_mul]
    have hiff : golaySyndromeMap (word24OfReg (flipBitCoord k u)) = s ↔
        golaySyndromeMap (word24OfReg u) = s + golaySyndromeMap (Pi.single k (1 : F₂)) := by
      rw [word24OfReg_flipBitCoord, map_add]
      constructor
      · intro h
        calc
          golaySyndromeMap (word24OfReg u)
              = golaySyndromeMap (word24OfReg u) +
                  (golaySyndromeMap (Pi.single k 1) + golaySyndromeMap (Pi.single k 1)) := by
                rw [h2, add_zero]
          _ = (golaySyndromeMap (word24OfReg u) + golaySyndromeMap (Pi.single k 1)) +
                golaySyndromeMap (Pi.single k 1) := by rw [add_assoc]
          _ = s + golaySyndromeMap (Pi.single k 1) := by rw [h]
      · intro h
        rw [h, add_assoc, h2, add_zero]
    by_cases hs : golaySyndromeMap (word24OfReg u) = s + golaySyndromeMap (Pi.single k (1 : F₂))
    · have lhs_hs : golaySyndromeMap (word24OfReg (flipBitCoord k u)) = s := hiff.mpr hs
      simp only [hs, lhs_hs, ↓reduceIte]
    · have lhs_not : golaySyndromeMap (word24OfReg (flipBitCoord k u)) ≠ s :=
        fun h => hs (hiff.mp h)
      simp only [hs, lhs_not, ↓reduceIte]
  · simp [huv]

theorem bitOp_bitX_mul_syndromeProj (k : Fin 24) (s : Msg12) :
    bitOp k bitX * syndromeProj s =
      syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) * bitOp k bitX := by
  have h := congrArg (fun M => M * bitOp k bitX) (bitOp_bitX_conj_syndromeProj k s)
  have hsq : bitOp k bitX * bitOp k bitX = 1 := by
    rw [← bitOp_mul, bitX_mul_self, bitOp_one]
  simpa [Matrix.mul_assoc, hsq] using h

private theorem jwString_comm_syndromeProj (k : Fin 24) (s : Msg12) :
    jwString k * syndromeProj s = syndromeProj s * jwString k := by
  dsimp [jwString]
  rw [syndromeProj_eq_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.diagonal_apply_eq, mul_comm]
  · simp [huv]

theorem jwPlus_conj_syndromeProj (k : Fin 24) (s : Msg12) :
    jwPlus k * syndromeProj s * jwPlus k =
      syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) := by
  dsimp [jwPlus]
  calc
    (jwString k * bitOp k bitX) * syndromeProj s * (jwString k * bitOp k bitX)
        = (jwString k * bitOp k bitX) * syndromeProj s * (bitOp k bitX * jwString k) := by
          rw [← jwString_comm_bitOp_of_le (le_refl k) bitX]
    _ = jwString k * (bitOp k bitX * syndromeProj s * bitOp k bitX) * jwString k := by
          simp only [Matrix.mul_assoc]
    _ = jwString k * syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) * jwString k := by
          rw [bitOp_bitX_conj_syndromeProj]
    _ = syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) * (jwString k * jwString k) := by
          rw [jwString_comm_syndromeProj, Matrix.mul_assoc]
    _ = syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) := by
          rw [jwString_sq, Matrix.mul_one]

theorem jwPlus_mul_syndromeProj (k : Fin 24) (s : Msg12) :
    jwPlus k * syndromeProj s =
      syndromeProj (s + golaySyndromeMap (Pi.single k (1 : F₂))) * jwPlus k := by
  have h := congrArg (fun M => M * jwPlus k) (jwPlus_conj_syndromeProj k s)
  simpa [Matrix.mul_assoc, jwPlus_sq k] using h

theorem golaySyndromeMap_single_ne_zero (k : Fin 24) :
    golaySyndromeMap (Pi.single k (1 : F₂)) ≠ 0 := by
  have hwt : hammingWeight (Pi.single k (1 : F₂) : Word24) = 1 := by
    dsimp [hammingWeight]
    have hf : (Finset.univ.filter fun i : Fin 24 => (Pi.single k (1 : F₂) : Word24) i ≠ 0) =
        {k} := by
      ext i
      by_cases hi : i = k <;> simp [hi]
    rw [hf, Finset.card_singleton]
  exact golaySyndromeMap_ne_zero_of_weight_le_seven
    (by intro h; have := congrFun h k; simp at this)
    (by omega)

theorem golayCodeProj_bitOp_bitX_golayCodeProj (k : Fin 24) :
    golayCodeProj * bitOp k bitX * golayCodeProj = 0 := by
  dsimp [golayCodeProj]
  rw [Matrix.mul_assoc, bitOp_bitX_mul_syndromeProj, ← Matrix.mul_assoc, zero_add,
    syndromeProj_mul_of_ne (golaySyndromeMap_single_ne_zero k).symm, Matrix.zero_mul]

theorem golayCodeProj_jwPlus_golayCodeProj (k : Fin 24) :
    golayCodeProj * jwPlus k * golayCodeProj = 0 := by
  dsimp [golayCodeProj]
  rw [Matrix.mul_assoc, jwPlus_mul_syndromeProj, ← Matrix.mul_assoc, zero_add,
    syndromeProj_mul_of_ne (golaySyndromeMap_single_ne_zero k).symm, Matrix.zero_mul]

end BitwordSyndromeProjectors

end InfoGeometry.Canonical.TurynGolayBitwordSyndrome
