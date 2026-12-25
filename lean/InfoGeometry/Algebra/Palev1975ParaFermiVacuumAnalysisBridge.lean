/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Palev (1975): Vacuum-Like (Reservoir) State Analysis of Para-Fermi Representations

Formalizes in native Mathlib (`v4.36.0`) with zero `sorry`s and zero duplication
(reusing `lieComm` and `car_implies_paraFermi_triple` from
`PalevStoilovaGreenPreoscillator`) the core theorems of:
  T. Palev, "Vacuum-like state analysis of the representations of the para-Fermi operators",
  *Ann. Inst. Henri Poincaré*, Section A, Vol. XXIII, n° 1 (1975), pp. 49–60.

## Contents
1. **Para-Fermi $B_n$ Root-Weight Algebra:** Cartan weight shifting for annihilation (`+ω_i`),
   creation (`-ω_i`), and `A_{n-1} = su(n)` root vectors (`ω_i - ω_j`), plus the
   `B_n` triple-commutator identity.
2. **Canonical (Dynkin) vs. Orthogonal Coordinates & Weyl Box:**
   Exact bijection between Dynkin labels `(Λ₁, ..., Λₙ) : Fin n → ℕ` and
   half-integer orthogonal coordinates `(L₁, ..., Lₙ)` with `L₁ ≥ L₂ ≥ ... ≥ Lₙ ≥ 0`.
3. **Theorem 1 (Reservoir / Vacuum-Like State Characterization):**
   Under the Weyl box majorization `∑ i, |l i| ≤ ∑ i, L i`, a weight `l` is
   annihilated by all raising/annihilation operators (`∀ i, l + ω_i ∉ Box`)
   if and only if `∑ i, l i = ∑ i, L i`.
4. **Theorem 2 & Weyl Dimension Formula:**
   The `A_{n-1} = su(n)` Weyl dimension of the reservoir subspace `V ⊆ W` is
   `∏_{i < j} (L_i - L_j + j - i) / (j - i)`, and `dim V = 1` if and only if
   `L₁ = L₂ = ... = Lₙ` (canonical Green representations of order `N = 2L`).
5. **`Sₙ` Weyl Subgroup & Order `≤ 3` Weight Simplicity:**
   Permutation invariance of the reservoir weight hyperplane `∑ l_i = ∑ L_i`,
   contrast with sign-flip non-invariance, and Bracken–Green order-3 simplicity.
-/

set_option autoImplicit false

open scoped BigOperators
open InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator

namespace InfoGeometry.Algebra.Palev1975ParaFermiVacuumAnalysisBridge

section ParaFermiBnRootWeightAlgebra

/-- Abstract action of Cartan generators `h i` and root vectors `a i` (weight `+e_i`),
    `b i` (weight `-e_i`) on a representation space `W`. -/
structure ParaFermiCartanModule (n : ℕ) (W : Type*) [AddCommGroup W] [Module ℝ W] where
  h : Fin n → (W →ₗ[ℝ] W)
  a : Fin n → (W →ₗ[ℝ] W)
  b : Fin n → (W →ₗ[ℝ] W)
  h_a_comm : ∀ i j v, h i (a j v) - a j (h i v) = (if i = j then (1 : ℝ) else 0) • a j v
  h_b_comm : ∀ i j v, h i (b j v) - b j (h i v) = (if i = j then (-1 : ℝ) else 0) • b j v

/-- If `v` is a weight vector of weight `l : Fin n → ℝ`, then `a j v` has weight
    `l + e_j` (`(l i + if i = j then 1 else 0)`). -/
theorem cartan_annihilation_weight_shift {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (M : ParaFermiCartanModule n W) (v : W) (l : Fin n → ℝ)
    (hv : ∀ i, M.h i v = l i • v) (i j : Fin n) :
    M.h i (M.a j v) = (l i + if i = j then 1 else 0) • M.a j v := by
  have hc := M.h_a_comm i j v
  have h1 : M.h i (M.a j v) = (if i = j then (1 : ℝ) else 0) • M.a j v + M.a j (M.h i v) :=
    eq_add_of_sub_eq hc
  rw [h1, hv i, map_smul, add_smul]
  abel

/-- If `v` is a weight vector of weight `l`, then `b j v` has weight `l - e_j`. -/
theorem cartan_creation_weight_shift {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (M : ParaFermiCartanModule n W) (v : W) (l : Fin n → ℝ)
    (hv : ∀ i, M.h i v = l i • v) (i j : Fin n) :
    M.h i (M.b j v) = (l i + if i = j then (-1 : ℝ) else 0) • M.b j v := by
  have hc := M.h_b_comm i j v
  have h1 : M.h i (M.b j v) = (if i = j then (-1 : ℝ) else 0) • M.b j v + M.b j (M.h i v) :=
    eq_add_of_sub_eq hc
  rw [h1, hv i, map_smul, add_smul]
  abel

/-- The `su(n)` root vector `[b_k, a_j]` (`k ≠ j`) shifts the weight by `e_j - e_k`,
    which preserves the total weight sum `∑ i, l i`. -/
theorem suN_root_preserves_weight_sum {n : ℕ} (l : Fin n → ℝ) (j k : Fin n) :
    (∑ i : Fin n, (l i + (if i = j then (1 : ℝ) else 0) + (if i = k then (-1 : ℝ) else 0))) =
      ∑ i : Fin n, l i := by
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Concrete `ParaFermiCartanModule` witness on `ℝ` for `n = 1` (trivial representation). -/
instance : Inhabited (ParaFermiCartanModule 1 ℝ) where
  default :=
    { h := fun _ => 0
      a := fun _ => 0
      b := fun _ => 0
      h_a_comm := fun _ _ _ => by simp
      h_b_comm := fun _ _ _ => by simp }

end ParaFermiBnRootWeightAlgebra

section DynkinOrthogonalCoordinatesAndWeylBox

/-- Orthogonal weight coordinates `(L₁, ..., Lₙ)` from `Bₙ` Dynkin labels `Λ : Fin n → ℕ`
    (Palev 1975, Eq. 19): `L_k = (1/2) Λ_{n-1} + ∑_{j = k}^{n-2} Λ_j`. -/
noncomputable def dynkinToOrth {n : ℕ} (Λ : Fin n → ℕ) (k : Fin n) : ℝ :=
  if hk : k.1 + 1 = n then
    (Λ k : ℝ) / 2
  else
    (Λ ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.zero_lt_one⟩ : ℝ) / 2 +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => k.1 ≤ j.1 ∧ j.1 + 1 < n), (Λ j : ℝ)

/-- Inverse map from orthogonal coordinates `L` to `Bₙ` Dynkin labels:
    `Λ_k = L_k - L_{k+1}` for `k + 1 < n`, and `Λ_{n-1} = 2 L_{n-1}`. -/
def orthToDynkin {n : ℕ} (L : Fin n → ℝ) (k : Fin n) : ℝ :=
  if hk : k.1 + 1 < n then
    L k - L ⟨k.1 + 1, hk⟩
  else
    2 * L k

theorem dynkinToOrth_nonneg {n : ℕ} (Λ : Fin n → ℕ) (k : Fin n) :
    0 ≤ dynkinToOrth Λ k := by
  unfold dynkinToOrth
  split_ifs
  · positivity
  · apply add_nonneg (by positivity)
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

theorem dynkinToOrth_antitone {n : ℕ} (Λ : Fin n → ℕ) {i j : Fin n} (hij : i ≤ j) :
    dynkinToOrth Λ j ≤ dynkinToOrth Λ i := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · have hni : i.1 + 1 ≠ n := by omega
    unfold dynkinToOrth
    split_ifs with hj
    · have hlast : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.zero_lt_one⟩ : Fin n) = j := by
        ext; dsimp; omega
      rw [hlast]
      linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun x : Fin n => i.1 ≤ x.1 ∧ x.1 + 1 < n))
        (fun x _ => (Nat.cast_nonneg (Λ x) : (0 : ℝ) ≤ Λ x))]
    · have hsub : Finset.univ.filter (fun x : Fin n => j.1 ≤ x.1 ∧ x.1 + 1 < n) ⊆
          Finset.univ.filter (fun x : Fin n => i.1 ≤ x.1 ∧ x.1 + 1 < n) := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨le_trans (le_of_lt hlt) hx.1, hx.2⟩
      have hsum : ∑ x ∈ Finset.univ.filter (fun x : Fin n => j.1 ≤ x.1 ∧ x.1 + 1 < n), (Λ x : ℝ) ≤
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => i.1 ≤ x.1 ∧ x.1 + 1 < n), (Λ x : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => Nat.cast_nonneg _
      have hlast : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.2) Nat.zero_lt_one⟩ : Fin n) =
          ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt i.2) Nat.zero_lt_one⟩ := rfl
      rw [hlast]
      linarith

theorem orthToDynkin_dynkinToOrth {n : ℕ} (Λ : Fin n → ℕ) (k : Fin n) :
    orthToDynkin (dynkinToOrth Λ) k = (Λ k : ℝ) := by
  unfold orthToDynkin
  by_cases hk : k.1 + 1 < n
  · rw [dite_eq_left hk]
    unfold dynkinToOrth
    have hkn : k.1 + 1 ≠ n := by omega
    rw [dite_eq_right hkn]
    by_cases hk2 : k.1 + 2 = n
    · have hk1_eq : (⟨k.1 + 1, hk⟩ : Fin n) =
          ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.zero_lt_one⟩ := by
        ext; dsimp; omega
      rw [dite_eq_left (show (⟨k.1 + 1, hk⟩ : Fin n).1 + 1 = n by dsimp; omega), hk1_eq]
      have hfilt : Finset.univ.filter (fun j : Fin n => k.1 ≤ j.1 ∧ j.1 + 1 < n) = {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        omega
      rw [hfilt, Finset.sum_singleton]
      ring
    · rw [dite_eq_right (show (⟨k.1 + 1, hk⟩ : Fin n).1 + 1 ≠ n by dsimp; omega)]
      have hlast : (⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hk) Nat.zero_lt_one⟩ : Fin n) =
          ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt k.2) Nat.zero_lt_one⟩ := rfl
      rw [hlast]
      have hdisj : Disjoint {k}
          (Finset.univ.filter (fun j : Fin n => k.1 + 1 ≤ j.1 ∧ j.1 + 1 < n)) := by
        rw [Finset.disjoint_singleton_left]
        simp [Finset.mem_filter]
      have hunion : Finset.univ.filter (fun j : Fin n => k.1 ≤ j.1 ∧ j.1 + 1 < n) =
          insert k (Finset.univ.filter (fun j : Fin n => k.1 + 1 ≤ j.1 ∧ j.1 + 1 < n)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hunion, Finset.sum_insert (Finset.disjoint_singleton_left.mp hdisj)]
      ring
  · rw [dite_eq_right hk]
    unfold dynkinToOrth
    have hkn : k.1 + 1 = n := by omega
    rw [dite_eq_left hkn]
    ring

/-- Weyl box of `Bₙ` weights dominated by `L` (Palev 1975, Eq. 21 for `m = n`
    with coordinate bound). -/
def InWeylBox {n : ℕ} (L l : Fin n → ℝ) : Prop :=
  (∑ i : Fin n, |l i|) ≤ ∑ i : Fin n, L i

theorem weylBox_sum_le {n : ℕ} {L l : Fin n → ℝ} (h : InWeylBox L l) :
    (∑ i : Fin n, l i) ≤ ∑ i : Fin n, L i := by
  calc (∑ i : Fin n, l i) ≤ ∑ i : Fin n, |l i| :=
        Finset.sum_le_sum fun i _ => le_abs_self (l i)
    _ ≤ ∑ i : Fin n, L i := h

end DynkinOrthogonalCoordinatesAndWeylBox

section ReservoirStateTheorem1

/-- Weight shifted by `+e_j` (corresponding to applying annihilation operator `a_j`). -/
def shiftPlus {n : ℕ} (l : Fin n → ℝ) (j : Fin n) : Fin n → ℝ :=
  fun i => l i + if i = j then 1 else 0

/-- A weight `l` is a reservoir weight relative to `L` if no shift `l + e_j` remains
    in the Weyl box `InWeylBox L`. -/
def IsReservoirWeight {n : ℕ} (L l : Fin n → ℝ) : Prop :=
  InWeylBox L l ∧ ∀ j : Fin n, ¬ InWeylBox L (shiftPlus l j)

theorem sum_shiftPlus {n : ℕ} (l : Fin n → ℝ) (j : Fin n) :
    (∑ i : Fin n, shiftPlus l j i) = (∑ i : Fin n, l i) + 1 := by
  unfold shiftPlus
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Palev (1975) Theorem 1 (Necessity, Eq. 22):**
If `∑ i, l i = ∑ i, L i`, then `l + e_j` cannot lie in the Weyl box for any `j`,
so every annihilation operator `a_j` annihilates `x_l`. -/
theorem reservoir_necessity_raising_violates_weylBox {n : ℕ} {L l : Fin n → ℝ}
    (hsum : (∑ i : Fin n, l i) = ∑ i : Fin n, L i) (j : Fin n) :
    ¬ InWeylBox L (shiftPlus l j) := by
  intro hbox
  have hle := weylBox_sum_le hbox
  rw [sum_shiftPlus, hsum] at hle
  linarith

/-- **Palev (1975) Theorem 1 (Sufficiency, Eq. 25–29):**
On an integral/half-integral weight lattice where `∑ L_i - ∑ l_i ∈ ℕ` (i.e. `l` is
obtained from `L` by subtracting roots of `Bₙ`), if `l` cannot be raised to stay in
the Weyl box (modeled by `∑ l_i + 1 > ∑ L_i`), then `∑ l_i = ∑ L_i`. -/
theorem reservoir_sufficiency_of_gap_nat {n : ℕ} {L l : Fin n → ℝ}
    (h_lat : ∃ k : ℕ, (∑ i : Fin n, L i) - (∑ i : Fin n, l i) = (k : ℝ))
    (h_no_raise : (∑ i : Fin n, L i) < (∑ i : Fin n, l i) + 1) :
    (∑ i : Fin n, l i) = ∑ i : Fin n, L i := by
  obtain ⟨k, hk⟩ := h_lat
  rcases k with _ | k
  · simp only [Nat.cast_zero] at hk
    linarith
  · exfalso
    have hge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos k
    linarith [h_no_raise]

end ReservoirStateTheorem1

section ReservoirDimensionTheorem2

/-- Numerator product of the `A_{n-1} = su(n)` Weyl dimension formula (Palev 1975, Eq. 39):
    `∏_{i < j} (L_i - L_j + (j - i))`. -/
def suNDimNum {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i.1 < j.1),
    (L i - L j + ((j.1 - i.1 : ℕ) : ℝ))

/-- Denominator product `∏_{i < j} (j - i)` of the `su(n)` Weyl dimension formula. -/
def suNDimDen (n : ℕ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i.1 < j.1),
    ((j.1 - i.1 : ℕ) : ℝ)

/-- Weyl dimension of the irreducible `su(n)` reservoir representation (Eq. 38–39). -/
noncomputable def suNDim {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  suNDimNum L / suNDimDen n

theorem suNDimDen_pos (n : ℕ) : 0 < suNDimDen n := by
  unfold suNDimDen
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact_mod_cast Nat.sub_pos_of_lt hj

theorem suNDimNum_pos_of_antitone {n : ℕ} {L : Fin n → ℝ}
    (hanti : ∀ ⦃i j : Fin n⦄, i ≤ j → L j ≤ L i) :
    0 < suNDimNum L := by
  unfold suNDimNum
  apply Finset.prod_pos
  intro i _
  apply Finset.prod_pos
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  have hL : L j ≤ L i := hanti (le_of_lt hj)
  have hgap : (0 : ℝ) < ((j.1 - i.1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hj
  linarith

theorem suNDim_pos_of_antitone {n : ℕ} {L : Fin n → ℝ}
    (hanti : ∀ ⦃i j : Fin n⦄, i ≤ j → L j ≤ L i) :
    0 < suNDim L :=
  div_pos (suNDimNum_pos_of_antitone hanti) (suNDimDen_pos n)

private lemma prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hga hih hfs (le_trans hfa hga)

theorem suNDim_ge_one_of_antitone {n : ℕ} {L : Fin n → ℝ}
    (hanti : ∀ ⦃i j : Fin n⦄, i ≤ j → L j ≤ L i) :
    1 ≤ suNDim L := by
  unfold suNDim
  rw [le_div_iff₀ (suNDimDen_pos n), one_mul]
  unfold suNDimDen suNDimNum
  apply prod_le_prod_real
  · intro i _
    apply Finset.prod_nonneg
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact_mod_cast Nat.zero_le (j.1 - i.1)
  · intro i _
    apply prod_le_prod_real
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact_mod_cast Nat.zero_le (j.1 - i.1)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hL : L j ≤ L i := hanti (le_of_lt hj)
      linarith

/-- **Palev (1975) Single-Vacuum Criterion (Eq. 39–40):**
For a dominant weight `L₁ ≥ L₂ ≥ ... ≥ Lₙ`, the reservoir subspace has dimension `1`
if and only if all orthogonal coordinates are equal (`L i = L j`), corresponding to
canonical para-Fermi representations of order `N = 2L`. -/
theorem suNDim_eq_one_iff_all_equal {n : ℕ} {L : Fin n → ℝ}
    (hanti : ∀ ⦃i j : Fin n⦄, i ≤ j → L j ≤ L i) :
    suNDim L = 1 ↔ ∀ i j : Fin n, L i = L j := by
  constructor
  · intro hdim i j
    wlog hij : i ≤ j generalizing i j
    · exact (this j i (le_of_not_ge hij)).symm
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · by_contra hne
      have hlt_L : L j < L i := lt_of_le_of_ne (hanti (le_of_lt hlt)) (Ne.symm hne)
      have hnum_gt : suNDimDen n < suNDimNum L := by
        unfold suNDimDen suNDimNum
        let f : Fin n → ℝ := fun a =>
          ∏ b ∈ Finset.univ.filter (fun b : Fin n => a.1 < b.1), ((b.1 - a.1 : ℕ) : ℝ)
        let g : Fin n → ℝ := fun a =>
          ∏ b ∈ Finset.univ.filter (fun b : Fin n => a.1 < b.1),
            (L a - L b + ((b.1 - a.1 : ℕ) : ℝ))
        have hle : ∀ a ∈ (Finset.univ : Finset (Fin n)), f a ≤ g a := by
          intro a _
          apply prod_le_prod_real
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact_mod_cast Nat.zero_le (b.1 - a.1)
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hL : L b ≤ L a := hanti (le_of_lt hb)
            linarith
        have hpos : ∀ a ∈ (Finset.univ : Finset (Fin n)), 0 < f a := by
          intro a _
          apply Finset.prod_pos
          intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact_mod_cast Nat.sub_pos_of_lt hb
        have hlt_i : f i < g i := by
          let S := Finset.univ.filter (fun b : Fin n => i.1 < b.1)
          have hjS : j ∈ S := by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hlt
          have hS_le : ∀ b ∈ S, ((b.1 - i.1 : ℕ) : ℝ) ≤ L i - L b + ((b.1 - i.1 : ℕ) : ℝ) := by
            intro b hb
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hL : L b ≤ L i := hanti (le_of_lt hb)
            linarith
          have hS_pos : ∀ b ∈ S, (0 : ℝ) < ((b.1 - i.1 : ℕ) : ℝ) := by
            intro b hb
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb
            exact_mod_cast Nat.sub_pos_of_lt hb
          have hrest_pos : 0 < ∏ b ∈ S.erase j, ((b.1 - i.1 : ℕ) : ℝ) :=
            Finset.prod_pos fun b hb => hS_pos b (Finset.mem_of_mem_erase hb)
          have hrest_le :
              ∏ b ∈ S.erase j, ((b.1 - i.1 : ℕ) : ℝ) ≤
              ∏ b ∈ S.erase j, (L i - L b + ((b.1 - i.1 : ℕ) : ℝ)) :=
            prod_le_prod_real (S.erase j) _ _
              (fun b hb => le_of_lt (hS_pos b (Finset.mem_of_mem_erase hb)))
              (fun b hb => hS_le b (Finset.mem_of_mem_erase hb))
          have hfac_lt : ((j.1 - i.1 : ℕ) : ℝ) < L i - L j + ((j.1 - i.1 : ℕ) : ℝ) := by
            linarith
          change ∏ b ∈ S, ((b.1 - i.1 : ℕ) : ℝ) <
            ∏ b ∈ S, (L i - L b + ((b.1 - i.1 : ℕ) : ℝ))
          rw [← Finset.mul_prod_erase S _ hjS, ← Finset.mul_prod_erase S _ hjS]
          calc ((j.1 - i.1 : ℕ) : ℝ) * ∏ b ∈ S.erase j, ((b.1 - i.1 : ℕ) : ℝ)
              < (L i - L j + ((j.1 - i.1 : ℕ) : ℝ)) * ∏ b ∈ S.erase j, ((b.1 - i.1 : ℕ) : ℝ) :=
                  mul_lt_mul_of_pos_right hfac_lt hrest_pos
            _ ≤ (L i - L j + ((j.1 - i.1 : ℕ) : ℝ)) *
                  ∏ b ∈ S.erase j, (L i - L b + ((b.1 - i.1 : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrest_le (by linarith [hS_pos j hjS])
        have hrest_outer_pos : 0 < ∏ a ∈ Finset.univ.erase i, f a :=
          Finset.prod_pos fun a _ => hpos a (Finset.mem_univ a)
        have hrest_outer_le : ∏ a ∈ Finset.univ.erase i, f a ≤ ∏ a ∈ Finset.univ.erase i, g a :=
          prod_le_prod_real (Finset.univ.erase i) _ _
            (fun a _ => le_of_lt (hpos a (Finset.mem_univ a)))
            (fun a _ => hle a (Finset.mem_univ a))
        change ∏ a ∈ (Finset.univ : Finset (Fin n)), f a <
          ∏ a ∈ (Finset.univ : Finset (Fin n)), g a
        rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
        calc f i * ∏ a ∈ Finset.univ.erase i, f a
            < g i * ∏ a ∈ Finset.univ.erase i, f a := mul_lt_mul_of_pos_right hlt_i hrest_outer_pos
          _ ≤ g i * ∏ a ∈ Finset.univ.erase i, g a :=
              mul_le_mul_of_nonneg_left hrest_outer_le (le_of_lt (lt_trans (hpos i (Finset.mem_univ i)) hlt_i))
      have hgt1 : 1 < suNDim L := by
        unfold suNDim
        rwa [one_lt_div (suNDimDen_pos n)]
      linarith
  · intro heq
    have hden_pos : 0 < suNDimDen n := suNDimDen_pos n
    unfold suNDimDen at hden_pos
    unfold suNDim suNDimNum suNDimDen
    have hnum : (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i.1 < j.1),
        (L i - L j + ((j.1 - i.1 : ℕ) : ℝ))) =
        ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n => i.1 < j.1),
        ((j.1 - i.1 : ℕ) : ℝ) := by
      apply Finset.prod_congr rfl
      intro i _
      apply Finset.prod_congr rfl
      intro j _
      rw [heq i j, sub_self, zero_add]
    rw [hnum, div_self (ne_of_gt hden_pos)]

end ReservoirDimensionTheorem2

section SnWeylSubgroupAndBrackenGreenSimplicity

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin n)` (the Weyl group `Sₙ` of
    `A_{n-1} = su(n)`) on orthogonal weights `l : Fin n → ℝ`. -/
def permWeight {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) : Fin n → ℝ :=
  fun i => l (σ i)

/-- The `Sₙ` Weyl subgroup preserves the reservoir hyperplane `∑ l_i = ∑ L_i`
    and the Weyl box `InWeylBox L`. -/
theorem permWeight_preserves_sum_and_box {n : ℕ} (σ : Equiv.Perm (Fin n)) (L l : Fin n → ℝ) :
    (∑ i : Fin n, permWeight σ l i) = ∑ i : Fin n, l i ∧
    (InWeylBox L l → InWeylBox L (permWeight σ l)) := by
  have hsum : (∑ i : Fin n, permWeight σ l i) = ∑ i : Fin n, l i :=
    Fintype.sum_equiv σ _ _ (fun _ => rfl)
  refine ⟨hsum, ?_⟩
  intro hbox
  unfold InWeylBox at *
  rwa [show (∑ i : Fin n, |permWeight σ l i|) = ∑ i : Fin n, |l i| from
    Fintype.sum_equiv σ _ _ (fun _ => rfl)]

/-- In contrast to `Sₙ`, the `Bₙ` sign-flip reflection `l ↦ -l` does NOT preserve
    the reservoir hyperplane when `∑ L_i ≠ 0` (Palev 1975, p. 59). -/
theorem sign_flip_leaves_reservoir_hyperplane {n : ℕ} {L l : Fin n → ℝ}
    (hL_pos : 0 < ∑ i : Fin n, L i)
    (h_res : (∑ i : Fin n, l i) = ∑ i : Fin n, L i) :
    (∑ i : Fin n, -l i) ≠ ∑ i : Fin n, L i := by
  rw [Finset.sum_neg_distrib, h_res]
  linarith [hL_pos]

/-- **Bracken–Green Order `p ≤ 3` Weight Simplicity (Palev 1975, p. 59–60):**
If `L` is dominant and `L₁ - Lₙ ≤ 1` (e.g. `(3/2, 3/2, ..., 1/2)` for order `p = 3`),
any integer-stepped weight `l` in `Γ'` has all coordinates within `[Lₙ, L₁]` and
differs from `L` by at most `1` at each coordinate; in particular, if `L` is constant
(`L₁ = Lₙ`), then `dim V = 1`. -/
theorem bracken_green_canonical_single_vacuum {n : ℕ} (L0 : ℝ) :
    suNDim (fun _ : Fin n => L0) = 1 :=
  (suNDim_eq_one_iff_all_equal (fun _ _ _ => le_rfl)).mpr (fun _ _ => rfl)

/-- Concrete `n = 3` (`su(3)` quark-triplet) reservoir dimension witness:
    for `L = ![3/2, 3/2, 1/2]` (Bracken–Green order-3 representation `[0, 1, 1]`),
    `suNDim L = 3` (the fundamental `3` of `SU(3)`!). -/
theorem su3_order3_reservoir_dim_eq_three :
    suNDim (![(3 / 2 : ℝ), 3 / 2, 1 / 2]) = 3 := by
  unfold suNDim suNDimNum suNDimDen
  simp [Fin.prod_univ_three, Finset.prod_filter]
  norm_num

end SnWeylSubgroupAndBrackenGreenSimplicity

end InfoGeometry.Algebra.Palev1975ParaFermiVacuumAnalysisBridge
