/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle
import InfoGeometry.Analysis.HilbertSpaceSchattenIdeals

/-!
# Infinite-Dimensional Bilateral Shift Witness for the Schwinger 2-Cocycle

This module instantiates `SchattenPeirceData` from
`InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle` on an explicit infinite-dimensional
operator ring `ToeplitzBandOp` over `ℤ`:

* **Ring `ToeplitzBandOp`:** Bi-infinite integer matrices `M : ℤ → ℤ → ℤ` that are band-limited
  (`M i j = 0` for `|i - j| > B`) and eventually Toeplitz along both `+∞` and `-∞` diagonals.
* **Trace-class ideal `finSuppIdeal`:** Finitely supported bi-infinite matrices (`I1 = I2 = finSuppIdeal`),
  together with the renormalized diagonal trace `regTrace : ToeplitzBandOp →+ ℤ` obtained by
  subtracting the unique asymptotic diagonal constants `(diagPos A, diagNeg A)` before summing.
* **Non-cobounding witness (`U_shift`, `U_inv`, `P_half`):**
  - `P_half = 1_{≥ 0}` satisfies `P_half ∉ finSuppIdeal` (proving genuine infinite rank).
  - The bilateral shift `U_shift` and its inverse `U_inv` commute (`U_shift * U_inv = U_inv * U_shift = 1`),
    belong to `g_res(P_half, finSuppIdeal)`, and evaluate the Schwinger cocycle to
    `ω_P(U_shift, U_inv) = 1 ≠ 0`.
  - Applying `schwingerCocycle_not_coboundary_of_commute` unconditionally proves
    `[ω_P] ≠ 0` (the Schwinger 2-cocycle is not a coboundary on `g_res`).
-/

namespace InfoGeometry.Canonical.BilateralShiftSchwingerWitness

open InfoGeometry.Canonical.AlgebraicSchattenSchwingerCocycle

section ToeplitzBandOps

/-- A matrix `M : ℤ → ℤ → ℤ` is band-limited if it vanishes outside a finite diagonal strip. -/
def IsBandLimited (M : ℤ → ℤ → ℤ) : Prop :=
  ∃ B : ℕ, ∀ i j : ℤ, (B : ℤ) < |i - j| → M i j = 0

/-- A matrix `M : ℤ → ℤ → ℤ` is eventually Toeplitz along both `+∞` and `-∞`. -/
def IsEventuallyToeplitz (M : ℤ → ℤ → ℤ) : Prop :=
  ∃ (N : ℕ) (cP cN : ℤ → ℤ),
    (∀ d i : ℤ, (N : ℤ) ≤ i → M (i + d) i = cP d) ∧
    (∀ d i : ℤ, i ≤ -(N : ℤ) → M (i + d) i = cN d)

/-- Predicate for band-limited eventually-Toeplitz bi-infinite matrices over `ℤ`. -/
structure IsToeplitzBand (M : ℤ → ℤ → ℤ) : Prop where
  band : IsBandLimited M
  toeplitz : IsEventuallyToeplitz M

/-- Algebra of band-limited eventually-Toeplitz bi-infinite matrices over `ℤ`. -/
abbrev ToeplitzBandOp : Type := { M : ℤ → ℤ → ℤ // IsToeplitzBand M }

@[ext]
theorem ToeplitzBandOp.ext {A B : ToeplitzBandOp} (h : ∀ i j, A.val i j = B.val i j) :
    A = B :=
  Subtype.ext (funext fun i => funext fun j => h i j)

/-- Zero matrix function. -/
def zeroFun : ℤ → ℤ → ℤ := fun _ _ => 0

/-- Identity matrix function. -/
def oneFun : ℤ → ℤ → ℤ := fun i j => if i = j then 1 else 0

/-- Matrix multiplication via `finsum` (well-defined because rows/columns are finitely supported). -/
noncomputable def mulFun (A B : ℤ → ℤ → ℤ) (i j : ℤ) : ℤ :=
  ∑ᶠ k : ℤ, A i k * B k j

lemma isToeplitzBand_zero : IsToeplitzBand zeroFun := by
  refine ⟨⟨0, fun _ _ _ => rfl⟩, ⟨0, fun _ => 0, fun _ => 0, ?_, ?_⟩⟩
  · intro _ _ _; rfl
  · intro _ _ _; rfl

lemma isToeplitzBand_one : IsToeplitzBand oneFun := by
  refine ⟨⟨0, fun i j hij => ?_⟩, ⟨0, fun d => if d = 0 then 1 else 0,
      fun d => if d = 0 then 1 else 0, ?_, ?_⟩⟩
  · have hne : i ≠ j := fun h => by subst h; simp at hij
    simp [oneFun, hne]
  · intro d i _
    simp [oneFun, add_eq_left]
  · intro d i _
    simp [oneFun, add_eq_left]

lemma isToeplitzBand_add {A B : ℤ → ℤ → ℤ} (hA : IsToeplitzBand A) (hB : IsToeplitzBand B) :
    IsToeplitzBand (fun i j => A i j + B i j) := by
  rcases hA.band with ⟨B1, hB1⟩
  rcases hB.band with ⟨B2, hB2⟩
  rcases hA.toeplitz with ⟨N1, cP1, cN1, hP1, hN1⟩
  rcases hB.toeplitz with ⟨N2, cP2, cN2, hP2, hN2⟩
  refine ⟨⟨max B1 B2, fun i j hij => ?_⟩,
    ⟨max N1 N2, fun d => cP1 d + cP2 d, fun d => cN1 d + cN2 d, ?_, ?_⟩⟩
  · have h1 : (B1 : ℤ) < |i - j| := lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_left _ _)) hij
    have h2 : (B2 : ℤ) < |i - j| := lt_of_le_of_lt (Int.ofNat_le.mpr (le_max_right _ _)) hij
    dsimp only; rw [hB1 i j h1, hB2 i j h2, add_zero]
  · intro d i hi
    have hi1 : (N1 : ℤ) ≤ i := le_trans (Int.ofNat_le.mpr (le_max_left _ _)) hi
    have hi2 : (N2 : ℤ) ≤ i := le_trans (Int.ofNat_le.mpr (le_max_right _ _)) hi
    dsimp only; rw [hP1 d i hi1, hP2 d i hi2]
  · intro d i hi
    have hi1 : i ≤ -(N1 : ℤ) := le_trans hi (neg_le_neg (Int.ofNat_le.mpr (le_max_left _ _)))
    have hi2 : i ≤ -(N2 : ℤ) := le_trans hi (neg_le_neg (Int.ofNat_le.mpr (le_max_right _ _)))
    dsimp only; rw [hN1 d i hi1, hN2 d i hi2]

lemma isToeplitzBand_neg {A : ℤ → ℤ → ℤ} (hA : IsToeplitzBand A) :
    IsToeplitzBand (fun i j => -A i j) := by
  rcases hA.band with ⟨B1, hB1⟩
  rcases hA.toeplitz with ⟨N1, cP1, cN1, hP1, hN1⟩
  refine ⟨⟨B1, fun i j hij => by dsimp only; rw [hB1 i j hij, neg_zero]⟩,
    ⟨N1, fun d => -cP1 d, fun d => -cN1 d, ?_, ?_⟩⟩
  · intro d i hi; dsimp only; rw [hP1 d i hi]
  · intro d i hi; dsimp only; rw [hN1 d i hi]

lemma isToeplitzBand_sub {A B : ℤ → ℤ → ℤ} (hA : IsToeplitzBand A) (hB : IsToeplitzBand B) :
    IsToeplitzBand (fun i j => A i j - B i j) := by
  simpa only [sub_eq_add_neg] using isToeplitzBand_add hA (isToeplitzBand_neg hB)

lemma mulFun_support_subset_left {A B : ℤ → ℤ → ℤ} {BA : ℕ}
    (hBA : ∀ i j : ℤ, (BA : ℤ) < |i - j| → A i j = 0) (i j : ℤ) :
    Function.support (fun k : ℤ => A i k * B k j) ⊆
      ↑(Finset.Icc (i - (BA : ℤ)) (i + (BA : ℤ))) := by
  intro k hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hgt : (BA : ℤ) < |i - k| := by
    rcases not_and_or.mp hnot with hlt | hlt
    · have h1 : (BA : ℤ) < i - k := by linarith
      exact lt_of_lt_of_le h1 (le_abs_self _)
    · have h1 : (BA : ℤ) < k - i := by linarith
      rw [← abs_neg]
      exact lt_of_lt_of_le (by linarith) (le_abs_self (-(i - k)))
  exact hk (by dsimp only; rw [hBA i k hgt, zero_mul])

lemma mulFun_support_subset_right {A B : ℤ → ℤ → ℤ} {BB : ℕ}
    (hBB : ∀ i j : ℤ, (BB : ℤ) < |i - j| → B i j = 0) (i j : ℤ) :
    Function.support (fun k : ℤ => A i k * B k j) ⊆
      ↑(Finset.Icc (j - (BB : ℤ)) (j + (BB : ℤ))) := by
  intro k hk
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hgt : (BB : ℤ) < |k - j| := by
    rcases not_and_or.mp hnot with hlt | hlt
    · have h1 : (BB : ℤ) < j - k := by linarith
      rw [← abs_neg]
      exact lt_of_lt_of_le (by linarith) (le_abs_self (-(k - j)))
    · have h1 : (BB : ℤ) < k - j := by linarith
      exact lt_of_lt_of_le h1 (le_abs_self _)
  exact hk (by dsimp only; rw [hBB k j hgt, mul_zero])

lemma mulFun_eq_sum_left {A B : ℤ → ℤ → ℤ} {BA : ℕ}
    (hBA : ∀ i j : ℤ, (BA : ℤ) < |i - j| → A i j = 0) (i j : ℤ) :
    mulFun A B i j = ∑ k ∈ Finset.Icc (i - (BA : ℤ)) (i + (BA : ℤ)), A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (mulFun_support_subset_left hBA i j)

lemma mulFun_eq_sum_right {A B : ℤ → ℤ → ℤ} {BB : ℕ}
    (hBB : ∀ i j : ℤ, (BB : ℤ) < |i - j| → B i j = 0) (i j : ℤ) :
    mulFun A B i j = ∑ k ∈ Finset.Icc (j - (BB : ℤ)) (j + (BB : ℤ)), A i k * B k j :=
  finsum_eq_sum_of_support_subset _ (mulFun_support_subset_right hBB i j)

lemma mulFun_hasFiniteSupport_left {A B : ℤ → ℤ → ℤ} (hA : IsBandLimited A) (i j : ℤ) :
    Function.HasFiniteSupport (fun k : ℤ => A i k * B k j) := by
  rcases hA with ⟨BA, hBA⟩
  exact Set.Finite.subset (Finset.finite_toSet _) (mulFun_support_subset_left hBA i j)

lemma isToeplitzBand_mul {A B : ℤ → ℤ → ℤ} (hA : IsToeplitzBand A) (hB : IsToeplitzBand B) :
    IsToeplitzBand (mulFun A B) := by
  rcases hA.band with ⟨BA, hBA⟩
  rcases hB.band with ⟨BB, hBB⟩
  rcases hA.toeplitz with ⟨NA, cPA, cNA, hPA, hNA⟩
  rcases hB.toeplitz with ⟨NB, cPB, cNB, hPB, hNB⟩
  refine ⟨⟨BA + BB, ?_⟩, ⟨NA + BB + NB,
    fun d => ∑ s ∈ Finset.Icc (-(BB : ℤ)) (BB : ℤ), cPA (d - s) * cPB s,
    fun d => ∑ s ∈ Finset.Icc (-(BB : ℤ)) (BB : ℤ), cNA (d - s) * cNB s, ?_, ?_⟩⟩
  · intro i j hij
    rw [mulFun_eq_sum_left hBA i j]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hik : |i - k| ≤ (BA : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have htri : |i - j| ≤ |i - k| + |k - j| := by
      calc |i - j| = |(i - k) + (k - j)| := by rw [sub_add_sub_cancel]
        _ ≤ |i - k| + |k - j| := abs_add_le (i - k) (k - j)
    have hkj : (BB : ℤ) < |k - j| := by
      have hcast : ((BA + BB : ℕ) : ℤ) = (BA : ℤ) + (BB : ℤ) := by omega
      linarith
    rw [hBB k j hkj, mul_zero]
  · intro d i hi
    rw [mulFun_eq_sum_right hBB (i + d) i]
    apply Finset.sum_bij (fun k _ => k - i)
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      constructor <;> linarith
    · intro k1 _ k2 _ h; linarith
    · intro s hs
      refine ⟨i + s, ?_, by ring⟩
      rw [Finset.mem_Icc] at hs ⊢
      constructor <;> linarith
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcast : ((NA + BB + NB : ℕ) : ℤ) = (NA : ℤ) + (BB : ℤ) + (NB : ℤ) := by omega
      have hik : (NA : ℤ) ≤ k := by linarith
      have hiB : (NB : ℤ) ≤ i := by linarith
      have h1 : A (i + d) k = cPA (d - (k - i)) := by
        have hsum : k + (d - (k - i)) = i + d := by ring
        conv_lhs => rw [← hsum]
        exact hPA (d - (k - i)) k hik
      have h2 : B k i = cPB (k - i) := by
        have hsum : i + (k - i) = k := by ring
        conv_lhs => rw [← hsum]
        exact hPB (k - i) i hiB
      rw [h1, h2]
  · intro d i hi
    rw [mulFun_eq_sum_right hBB (i + d) i]
    apply Finset.sum_bij (fun k _ => k - i)
    · intro k hk
      rw [Finset.mem_Icc] at hk ⊢
      constructor <;> linarith
    · intro k1 _ k2 _ h; linarith
    · intro s hs
      refine ⟨i + s, ?_, by ring⟩
      rw [Finset.mem_Icc] at hs ⊢
      constructor <;> linarith
    · intro k hk
      rw [Finset.mem_Icc] at hk
      have hcast : ((NA + BB + NB : ℕ) : ℤ) = (NA : ℤ) + (BB : ℤ) + (NB : ℤ) := by omega
      have hik : k ≤ -(NA : ℤ) := by linarith
      have hiB : i ≤ -(NB : ℤ) := by linarith
      have h1 : A (i + d) k = cNA (d - (k - i)) := by
        have hsum : k + (d - (k - i)) = i + d := by ring
        conv_lhs => rw [← hsum]
        exact hNA (d - (k - i)) k hik
      have h2 : B k i = cNB (k - i) := by
        have hsum : i + (k - i) = k := by ring
        conv_lhs => rw [← hsum]
        exact hNB (k - i) i hiB
      rw [h1, h2]

instance : Zero ToeplitzBandOp := ⟨⟨zeroFun, isToeplitzBand_zero⟩⟩
instance : One ToeplitzBandOp := ⟨⟨oneFun, isToeplitzBand_one⟩⟩
instance : Add ToeplitzBandOp :=
  ⟨fun A B => ⟨fun i j => A.val i j + B.val i j, isToeplitzBand_add A.property B.property⟩⟩
instance : Neg ToeplitzBandOp :=
  ⟨fun A => ⟨fun i j => -A.val i j, isToeplitzBand_neg A.property⟩⟩
instance : Sub ToeplitzBandOp :=
  ⟨fun A B => ⟨fun i j => A.val i j - B.val i j, isToeplitzBand_sub A.property B.property⟩⟩
noncomputable instance : Mul ToeplitzBandOp :=
  ⟨fun A B => ⟨mulFun A.val B.val, isToeplitzBand_mul A.property B.property⟩⟩

@[simp] lemma zero_val (i j : ℤ) : (0 : ToeplitzBandOp).val i j = 0 := rfl
@[simp] lemma one_val (i j : ℤ) : (1 : ToeplitzBandOp).val i j = oneFun i j := rfl
@[simp] lemma add_val (A B : ToeplitzBandOp) (i j : ℤ) : (A + B).val i j = A.val i j + B.val i j := rfl
@[simp] lemma neg_val (A : ToeplitzBandOp) (i j : ℤ) : (-A).val i j = -A.val i j := rfl
@[simp] lemma sub_val (A B : ToeplitzBandOp) (i j : ℤ) : (A - B).val i j = A.val i j - B.val i j := rfl
@[simp] lemma mul_val (A B : ToeplitzBandOp) (i j : ℤ) : (A * B).val i j = mulFun A.val B.val i j := rfl

noncomputable instance instRingToeplitzBandOp : Ring ToeplitzBandOp where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (-·)
  sub := (· - ·)
  mul := (· * ·)
  add_assoc A B C := by ext i j; simp [add_assoc]
  zero_add A := by ext i j; simp
  add_zero A := by ext i j; simp
  neg_add_cancel A := by ext i j; simp
  add_comm A B := by ext i j; simp [add_comm]
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  zero_mul A := by
    ext i j
    simp [mulFun, finsum_zero]
  mul_zero A := by
    ext i j
    simp [mulFun, finsum_zero]
  one_mul A := by
    ext i j
    change mulFun oneFun A.val i j = A.val i j
    rw [mulFun, finsum_eq_single _ i (fun k hki => by simp [oneFun, Ne.symm hki])]
    simp [oneFun]
  mul_one A := by
    ext i j
    change mulFun A.val oneFun i j = A.val i j
    rw [mulFun, finsum_eq_single _ j (fun k hkj => by simp [oneFun, hkj])]
    simp [oneFun]
  mul_assoc A B C := by
    ext i j
    rcases A.property.band with ⟨BA, hBA⟩
    rcases C.property.band with ⟨BC, hBC⟩
    change mulFun (mulFun A.val B.val) C.val i j = mulFun A.val (mulFun B.val C.val) i j
    rw [mulFun_eq_sum_right hBC i j, mulFun_eq_sum_left hBA i j]
    simp_rw [mulFun_eq_sum_left hBA _ _, mulFun_eq_sum_right hBC _ _]
    simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  left_distrib A B C := by
    ext i j
    change mulFun A.val (fun r s => B.val r s + C.val r s) i j =
      mulFun A.val B.val i j + mulFun A.val C.val i j
    simp_rw [mulFun, mul_add]
    exact finsum_add_distrib
      (mulFun_hasFiniteSupport_left A.property.band i j)
      (mulFun_hasFiniteSupport_left A.property.band i j)
  right_distrib A B C := by
    ext i j
    change mulFun (fun r s => A.val r s + B.val r s) C.val i j =
      mulFun A.val C.val i j + mulFun B.val C.val i j
    simp_rw [mulFun, add_mul]
    rcases C.property.band with ⟨BC, hBC⟩
    have hfin1 : Function.HasFiniteSupport (fun k => A.val i k * C.val k j) :=
      Set.Finite.subset (Finset.finite_toSet _) (mulFun_support_subset_right hBC i j)
    have hfin2 : Function.HasFiniteSupport (fun k => B.val i k * C.val k j) :=
      Set.Finite.subset (Finset.finite_toSet _) (mulFun_support_subset_right hBC i j)
    exact finsum_add_distrib hfin1 hfin2

end ToeplitzBandOps

section RenormalizedTraceAndIdeal

lemma exists_diagPos (A : ToeplitzBandOp) :
    ∃ (v : ℤ) (N : ℕ), ∀ i : ℤ, (N : ℤ) ≤ i → A.val i i = v := by
  rcases A.property.toeplitz with ⟨N, cP, _, hP, _⟩
  refine ⟨cP 0, N, fun i hi => ?_⟩
  simpa using hP 0 i hi

lemma exists_diagNeg (A : ToeplitzBandOp) :
    ∃ (v : ℤ) (N : ℕ), ∀ i : ℤ, i ≤ -(N : ℤ) → A.val i i = v := by
  rcases A.property.toeplitz with ⟨N, _, cN, _, hN⟩
  refine ⟨cN 0, N, fun i hi => ?_⟩
  simpa using hN 0 i hi

/-- Eventual `+∞` diagonal constant of a `ToeplitzBandOp`. -/
noncomputable def diagPos (A : ToeplitzBandOp) : ℤ :=
  Classical.choose (exists_diagPos A)

/-- Eventual `-∞` diagonal constant of a `ToeplitzBandOp`. -/
noncomputable def diagNeg (A : ToeplitzBandOp) : ℤ :=
  Classical.choose (exists_diagNeg A)

lemma diagPos_spec (A : ToeplitzBandOp) :
    ∃ N : ℕ, ∀ i : ℤ, (N : ℤ) ≤ i → A.val i i = diagPos A :=
  Classical.choose_spec (exists_diagPos A)

lemma diagNeg_spec (A : ToeplitzBandOp) :
    ∃ N : ℕ, ∀ i : ℤ, i ≤ -(N : ℤ) → A.val i i = diagNeg A :=
  Classical.choose_spec (exists_diagNeg A)

lemma diagPos_unique {A : ToeplitzBandOp} {v : ℤ} {N : ℕ}
    (hv : ∀ i : ℤ, (N : ℤ) ≤ i → A.val i i = v) : diagPos A = v := by
  rcases diagPos_spec A with ⟨M, hM⟩
  let i0 : ℤ := max (N : ℤ) (M : ℤ)
  have h1 : A.val i0 i0 = diagPos A := hM i0 (le_max_right _ _)
  have h2 : A.val i0 i0 = v := hv i0 (le_max_left _ _)
  linarith

lemma diagNeg_unique {A : ToeplitzBandOp} {v : ℤ} {N : ℕ}
    (hv : ∀ i : ℤ, i ≤ -(N : ℤ) → A.val i i = v) : diagNeg A = v := by
  rcases diagNeg_spec A with ⟨M, hM⟩
  let i0 : ℤ := min (-(N : ℤ)) (-(M : ℤ))
  have h1 : A.val i0 i0 = diagNeg A := hM i0 (min_le_right _ _)
  have h2 : A.val i0 i0 = v := hv i0 (min_le_left _ _)
  linarith

lemma diagPos_add (A B : ToeplitzBandOp) : diagPos (A + B) = diagPos A + diagPos B := by
  rcases diagPos_spec A with ⟨NA, hNA⟩
  rcases diagPos_spec B with ⟨NB, hNB⟩
  refine diagPos_unique (N := max NA NB) fun i hi => ?_
  have hiA : (NA : ℤ) ≤ i := le_trans (Int.ofNat_le.mpr (le_max_left _ _)) hi
  have hiB : (NB : ℤ) ≤ i := le_trans (Int.ofNat_le.mpr (le_max_right _ _)) hi
  change A.val i i + B.val i i = diagPos A + diagPos B
  rw [hNA i hiA, hNB i hiB]

lemma diagNeg_add (A B : ToeplitzBandOp) : diagNeg (A + B) = diagNeg A + diagNeg B := by
  rcases diagNeg_spec A with ⟨NA, hNA⟩
  rcases diagNeg_spec B with ⟨NB, hNB⟩
  refine diagNeg_unique (N := max NA NB) fun i hi => ?_
  have hiA : i ≤ -(NA : ℤ) := le_trans hi (neg_le_neg (Int.ofNat_le.mpr (le_max_left _ _)))
  have hiB : i ≤ -(NB : ℤ) := le_trans hi (neg_le_neg (Int.ofNat_le.mpr (le_max_right _ _)))
  change A.val i i + B.val i i = diagNeg A + diagNeg B
  rw [hNA i hiA, hNB i hiB]

/-- Normalized diagonal entries after subtracting `(diagPos A, diagNeg A)`. -/
noncomputable def regDiag (A : ToeplitzBandOp) (i : ℤ) : ℤ :=
  A.val i i - if 0 ≤ i then diagPos A else diagNeg A

lemma regDiag_add (A B : ToeplitzBandOp) (i : ℤ) :
    regDiag (A + B) i = regDiag A i + regDiag B i := by
  unfold regDiag
  change (A.val i i + B.val i i) - (if 0 ≤ i then diagPos (A + B) else diagNeg (A + B)) =
    (A.val i i - if 0 ≤ i then diagPos A else diagNeg A) +
      (B.val i i - if 0 ≤ i then diagPos B else diagNeg B)
  rw [diagPos_add, diagNeg_add]
  split_ifs <;> ring

lemma regDiag_support_subset (A : ToeplitzBandOp) :
    ∃ N : ℕ, Function.support (regDiag A) ⊆ ↑(Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
  rcases diagPos_spec A with ⟨NP, hNP⟩
  rcases diagNeg_spec A with ⟨NN, hNN⟩
  refine ⟨max NP NN, fun i hi => ?_⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hzero : regDiag A i = 0 := by
    unfold regDiag
    rcases not_and_or.mp hnot with hlt | hgt
    · have hiNN : i ≤ -(NN : ℤ) := by omega
      have hneg : ¬ (0 ≤ i) := by omega
      simp only [hneg, ↓reduceIte, hNN i hiNN, sub_self]
    · have hiNP : (NP : ℤ) ≤ i := by omega
      have hpos : 0 ≤ i := by omega
      simp only [hpos, ↓reduceIte, hNP i hiNP, sub_self]
  exact hi hzero

lemma regDiag_hasFiniteSupport (A : ToeplitzBandOp) :
    Function.HasFiniteSupport (regDiag A) := by
  rcases regDiag_support_subset A with ⟨N, hN⟩
  exact Set.Finite.subset (Finset.finite_toSet _) hN

/-- Renormalized trace functional `regTrace : ToeplitzBandOp →+ ℤ`. -/
noncomputable def regTrace : ToeplitzBandOp →+ ℤ where
  toFun A := ∑ᶠ i : ℤ, regDiag A i
  map_zero' := by
    have hdp : diagPos 0 = 0 := diagPos_unique (N := 0) fun _ _ => rfl
    have hdn : diagNeg 0 = 0 := diagNeg_unique (N := 0) fun _ _ => rfl
    have hfn : regDiag (0 : ToeplitzBandOp) = fun _ => 0 := by
      funext i; unfold regDiag; rw [hdp, hdn]; change (0 : ℤ) - (if 0 ≤ i then 0 else 0) = 0; split_ifs <;> rfl
    rw [hfn, finsum_zero]
  map_add' A B := by
    have hfn : regDiag (A + B) = fun i => regDiag A i + regDiag B i := funext (regDiag_add A B)
    rw [hfn]
    exact finsum_add_distrib (regDiag_hasFiniteSupport A) (regDiag_hasFiniteSupport B)

/-- Ideal of finitely supported bi-infinite matrices inside `ToeplitzBandOp`. -/
def finSuppIdeal : AddSubgroup ToeplitzBandOp where
  carrier := { A : ToeplitzBandOp |
    ∃ N : ℕ, ∀ i j : ℤ, (N : ℤ) ≤ |i| ∨ (N : ℤ) ≤ |j| → A.val i j = 0 }
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro A B ⟨NA, hA⟩ ⟨NB, hB⟩
    refine ⟨max NA NB, fun i j hij => ?_⟩
    have hijA : (NA : ℤ) ≤ |i| ∨ (NA : ℤ) ≤ |j| := hij.imp
      (fun h => le_trans (Int.ofNat_le.mpr (le_max_left _ _)) h)
      (fun h => le_trans (Int.ofNat_le.mpr (le_max_left _ _)) h)
    have hijB : (NB : ℤ) ≤ |i| ∨ (NB : ℤ) ≤ |j| := hij.imp
      (fun h => le_trans (Int.ofNat_le.mpr (le_max_right _ _)) h)
      (fun h => le_trans (Int.ofNat_le.mpr (le_max_right _ _)) h)
    change A.val i j + B.val i j = 0
    rw [hA i j hijA, hB i j hijB, add_zero]
  neg_mem' := by
    rintro A ⟨NA, hA⟩
    exact ⟨NA, fun i j hij => by change -A.val i j = 0; rw [hA i j hij, neg_zero]⟩

lemma finSuppIdeal_mul_left (A : ToeplitzBandOp) {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal) :
    A * K ∈ finSuppIdeal := by
  rcases hK with ⟨NK, hNK⟩
  rcases A.property.band with ⟨BA, hBA⟩
  refine ⟨NK + BA, fun i j hij => ?_⟩
  change mulFun A.val K.val i j = 0
  rw [mulFun_eq_sum_left hBA i j]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_Icc] at hk
  rcases hij with hi | hj
  · have htri : |i| ≤ |i - k| + |k| := by
      calc |i| = |(i - k) + k| := by rw [sub_add_cancel]
        _ ≤ |i - k| + |k| := abs_add_le (i - k) k
    have hik : |i - k| ≤ (BA : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hkN : (NK : ℤ) ≤ |k| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      linarith
    rw [hNK k j (Or.inl hkN), mul_zero]
  · have hjN : (NK : ℤ) ≤ |j| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      linarith
    rw [hNK k j (Or.inr hjN), mul_zero]

lemma finSuppIdeal_mul_right {K : ToeplitzBandOp} (A : ToeplitzBandOp) (hK : K ∈ finSuppIdeal) :
    K * A ∈ finSuppIdeal := by
  rcases hK with ⟨NK, hNK⟩
  rcases A.property.band with ⟨BA, hBA⟩
  refine ⟨NK + BA, fun i j hij => ?_⟩
  change mulFun K.val A.val i j = 0
  rw [mulFun_eq_sum_right hBA i j]
  apply Finset.sum_eq_zero
  intro k hk
  rw [Finset.mem_Icc] at hk
  rcases hij with hi | hj
  · have hiN : (NK : ℤ) ≤ |i| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      linarith
    rw [hNK i k (Or.inl hiN), zero_mul]
  · have htri : |j| ≤ |k - j| + |k| := by
      have hsum : j = -(k - j) + k := by ring
      calc |j| = |-(k - j) + k| := by rw [← hsum]
        _ ≤ |-(k - j)| + |k| := abs_add_le _ _
        _ = |k - j| + |k| := by rw [abs_neg]
    have hkj : |k - j| ≤ (BA : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
    have hkN : (NK : ℤ) ≤ |k| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      linarith
    rw [hNK i k (Or.inr hkN), zero_mul]

lemma diagPos_eq_zero_of_mem_finSupp {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal) :
    diagPos K = 0 := by
  rcases hK with ⟨NK, hNK⟩
  refine diagPos_unique (N := NK) fun i hi => hNK i i (Or.inl ?_)
  exact le_trans hi (le_abs_self i)

lemma diagNeg_eq_zero_of_mem_finSupp {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal) :
    diagNeg K = 0 := by
  rcases hK with ⟨NK, hNK⟩
  refine diagNeg_unique (N := NK) fun i hi => hNK i i (Or.inl ?_)
  exact le_trans (by linarith) (neg_le_abs i)

lemma regTrace_eq_sum_of_mem_finSupp {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal)
    {M : ℕ} (hM : ∀ i j : ℤ, (M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j| → K.val i j = 0) :
    regTrace K = ∑ i ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), K.val i i := by
  have hdp : diagPos K = 0 := diagPos_eq_zero_of_mem_finSupp hK
  have hdn : diagNeg K = 0 := diagNeg_eq_zero_of_mem_finSupp hK
  have hfun : regDiag K = fun i => K.val i i := by
    funext i; unfold regDiag; rw [hdp, hdn]; split_ifs <;> ring
  change ∑ᶠ i : ℤ, regDiag K i = _
  rw [hfun]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  rw [Finset.mem_coe, Finset.mem_Icc]
  by_contra hnot
  have hlt : (M : ℤ) ≤ |i| := by
    rcases not_and_or.mp hnot with h1 | h2 <;> [exact le_trans (by omega) (neg_le_abs i);
      exact le_trans (by omega) (le_abs_self i)]
  exact hi (hM i i (Or.inl hlt))

theorem regTrace_comm_finSupp (A : ToeplitzBandOp) {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal) :
    regTrace (A * K) = regTrace (K * A) := by
  have hAK : A * K ∈ finSuppIdeal := finSuppIdeal_mul_left A hK
  have hKA : K * A ∈ finSuppIdeal := finSuppIdeal_mul_right A hK
  rcases hK with ⟨NK, hNK⟩
  rcases A.property.band with ⟨BA, hBA⟩
  let M : ℕ := NK + BA
  have hAK_bnd : ∀ i j : ℤ, (M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j| → (A * K).val i j = 0 := by
    intro i j hij
    change mulFun A.val K.val i j = 0
    rw [mulFun_eq_sum_left hBA i j]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hij with hi | hj
    · have hik : |i - k| ≤ (BA : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |i| ≤ |i - k| + |k| := by
        calc |i| = |(i - k) + k| := by rw [sub_add_cancel]
          _ ≤ |i - k| + |k| := abs_add_le (i - k) k
      have hkN : (NK : ℤ) ≤ |k| := by
        have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
        linarith
      rw [hNK k j (Or.inl hkN), mul_zero]
    · have hjN : (NK : ℤ) ≤ |j| := by
        have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
        linarith
      rw [hNK k j (Or.inr hjN), mul_zero]
  have hKA_bnd : ∀ i j : ℤ, (M : ℤ) ≤ |i| ∨ (M : ℤ) ≤ |j| → (K * A).val i j = 0 := by
    intro i j hij
    change mulFun K.val A.val i j = 0
    rw [mulFun_eq_sum_right hBA i j]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hij with hi | hj
    · have hiN : (NK : ℤ) ≤ |i| := by
        have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
        linarith
      rw [hNK i k (Or.inl hiN), zero_mul]
    · have hkj : |k - j| ≤ (BA : ℤ) := abs_le.mpr ⟨by linarith, by linarith⟩
      have htri : |j| ≤ |k - j| + |k| := by
        have hsum : j = -(k - j) + k := by ring
        calc |j| = |-(k - j) + k| := by rw [← hsum]
          _ ≤ |-(k - j)| + |k| := abs_add_le _ _
          _ = |k - j| + |k| := by rw [abs_neg]
      have hkN : (NK : ℤ) ≤ |k| := by
        have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
        linarith
      rw [hNK i k (Or.inr hkN), zero_mul]
  rw [regTrace_eq_sum_of_mem_finSupp hAK hAK_bnd, regTrace_eq_sum_of_mem_finSupp hKA hKA_bnd]
  have hAK_row : ∀ i : ℤ, (A * K).val i i =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), A.val i k * K.val k i := by
    intro i
    change mulFun A.val K.val i i = _
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    have hkN : (NK : ℤ) ≤ |k| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      rcases not_and_or.mp hnot with h1 | h2 <;>
        [exact le_trans (by omega) (neg_le_abs k); exact le_trans (by omega) (le_abs_self k)]
    exact hk (by dsimp only; rw [hNK k i (Or.inl hkN), mul_zero])
  have hKA_row : ∀ i : ℤ, (K * A).val i i =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), K.val i k * A.val k i := by
    intro i
    change mulFun K.val A.val i i = _
    refine finsum_eq_sum_of_support_subset _ fun k hk => ?_
    rw [Finset.mem_coe, Finset.mem_Icc]
    by_contra hnot
    have hkN : (NK : ℤ) ≤ |k| := by
      have hcast : ((NK + BA : ℕ) : ℤ) = (NK : ℤ) + (BA : ℤ) := by omega
      rcases not_and_or.mp hnot with h1 | h2 <;>
        [exact le_trans (by omega) (neg_le_abs k); exact le_trans (by omega) (le_abs_self k)]
    exact hk (by dsimp only; rw [hNK i k (Or.inr hkN), zero_mul])
  simp_rw [hAK_row, hKA_row]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end RenormalizedTraceAndIdeal

section BilateralShiftWitness

/-- Hardy projection `P_half = 1_{≥ 0}` on `ℤ`. -/
def P_half : ToeplitzBandOp :=
  ⟨fun i j => if 0 ≤ i ∧ i = j then 1 else 0, by
    refine ⟨⟨0, fun i j hij => ?_⟩,
      ⟨1, fun d => if d = 0 then 1 else 0, fun _ => 0, ?_, ?_⟩⟩
    · have hne : i ≠ j := fun h => by subst h; simp at hij
      simp [hne]
    · intro d i hi
      have hi0 : (0 : ℤ) ≤ i := le_trans (by norm_num) hi
      by_cases hd : d = 0
      · subst hd; simp [hi0]
      · have hne : i + d ≠ i := fun h => hd (by linarith)
        simp [hd, hne]
    · intro d i hi
      have hneg : ¬ (0 ≤ i) := by omega
      by_cases hd : d = 0
      · subst hd; simp [hneg]
      · simp [show i + d ≠ i by intro h; exact hd (by omega)]⟩

lemma P_half_idem : P_half * P_half = P_half := by
  ext i j
  change mulFun P_half.val P_half.val i j = P_half.val i j
  rw [mulFun, finsum_eq_single _ i (fun k hki => by
    have hik : i ≠ k := Ne.symm hki
    simp [P_half, hik])]
  by_cases hi : 0 ≤ i <;> by_cases hij : i = j <;> simp [P_half, hi, hij]

/-- Bilateral forward shift `U_shift |j⟩ = |j + 1⟩`. -/
def U_shift : ToeplitzBandOp :=
  ⟨fun i j => if i = j + 1 then 1 else 0, by
    refine ⟨⟨1, fun i j hij => ?_⟩,
      ⟨0, fun d => if d = 1 then 1 else 0, fun d => if d = 1 then 1 else 0, ?_, ?_⟩⟩
    · have hne : i ≠ j + 1 := fun h => by subst h; norm_num at hij
      simp [hne]
    · intro d i _; simp
    · intro d i _; simp⟩

/-- Bilateral backward shift `U_inv |j⟩ = |j - 1⟩`. -/
def U_inv : ToeplitzBandOp :=
  ⟨fun i j => if i + 1 = j then 1 else 0, by
    refine ⟨⟨1, fun i j hij => ?_⟩,
      ⟨0, fun d => if d = -1 then 1 else 0, fun d => if d = -1 then 1 else 0, ?_, ?_⟩⟩
    · have hne : i + 1 ≠ j := fun h => by
        have h' : i - j = -1 := by omega
        rw [h'] at hij; norm_num at hij
      simp [hne]
    · intro d i _
      by_cases hd : d = -1 <;> [ (subst hd; simp); (simp [hd]; omega) ]
    · intro d i _
      by_cases hd : d = -1 <;> [ (subst hd; simp); (simp [hd]; omega) ]⟩

theorem U_shift_mul_U_inv : U_shift * U_inv = 1 := by
  ext i j
  change mulFun U_shift.val U_inv.val i j = oneFun i j
  rw [mulFun, finsum_eq_single _ (i - 1) (fun k hk => by
    have hne : i ≠ k + 1 := fun h => hk (by linarith)
    simp [U_shift, hne])]
  have h1 : U_shift.val i (i - 1) = 1 := by simp [U_shift]
  rw [h1, one_mul]
  by_cases hij : i = j <;> simp [U_inv, oneFun, hij]

theorem U_inv_mul_U_shift : U_inv * U_shift = 1 := by
  ext i j
  change mulFun U_inv.val U_shift.val i j = oneFun i j
  rw [mulFun, finsum_eq_single _ (i + 1) (fun k hk => by
    have hne : i + 1 ≠ k := hk.symm
    simp [U_inv, hne])]
  have h1 : U_inv.val i (i + 1) = 1 := by simp [U_inv]
  rw [h1, one_mul]
  by_cases hij : i = j <;> simp [U_shift, oneFun, hij]

/-- Concrete infinite-dimensional `SchattenPeirceData` over `ToeplitzBandOp` and `ℤ`. -/
noncomputable def bilateralShiftData : SchattenPeirceData ToeplitzBandOp ℤ where
  P := P_half
  idem := P_half_idem
  I1 := finSuppIdeal
  I2 := finSuppIdeal
  I1_mul_left := fun a {_} hk => finSuppIdeal_mul_left a hk
  I1_mul_right := fun {_} a hk => finSuppIdeal_mul_right a hk
  I2_mul_left := fun a {_} hu => finSuppIdeal_mul_left a hu
  I2_mul_right := fun {_} a hu => finSuppIdeal_mul_right a hu
  I2_mul_I2 := fun {_ _} hu _ => finSuppIdeal_mul_right _ hu
  τ := regTrace
  τ_comm_I1 := fun a {_} hk => regTrace_comm_finSupp a hk

/-- `P_half` is genuinely outside the trace-class ideal `finSuppIdeal`. -/
theorem P_half_not_mem_finSupp : P_half ∉ finSuppIdeal := by
  rintro ⟨N, hN⟩
  have hzero : P_half.val (N : ℤ) (N : ℤ) = 0 := hN (N : ℤ) (N : ℤ) (Or.inl (le_abs_self _))
  have hpos : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  simp [P_half, hpos] at hzero

theorem U_shift_inGRes : bilateralShiftData.inGRes U_shift := by
  show P_half * U_shift - U_shift * P_half ∈ finSuppIdeal
  refine ⟨2, fun i j hij => ?_⟩
  change (P_half * U_shift).val i j - (U_shift * P_half).val i j = 0
  have hL : (P_half * U_shift).val i j = if 0 ≤ i ∧ i = j + 1 then 1 else 0 := by
    change mulFun P_half.val U_shift.val i j = _
    rw [mulFun, finsum_eq_single _ i (fun k hk => by simp [P_half, Ne.symm hk])]
    by_cases hi : 0 ≤ i <;> by_cases hij1 : i = j + 1 <;> simp [P_half, U_shift, hi, hij1]
  have hR : (U_shift * P_half).val i j = if i = j + 1 ∧ 0 ≤ j then 1 else 0 := by
    change mulFun U_shift.val P_half.val i j = _
    rw [mulFun, finsum_eq_single _ j (fun k hk => by simp [P_half, hk])]
    by_cases hij1 : i = j + 1 <;> by_cases hj : 0 ≤ j <;> simp [P_half, U_shift, hij1, hj]
  rw [hL, hR]
  by_cases hij1 : i = j + 1
  · subst hij1
    by_cases hj1 : 0 ≤ j + 1 <;> by_cases hj0 : 0 ≤ j
    · simp [hj1, hj0]
    · have hj_eq : j = -1 := by omega
      subst hj_eq
      norm_num at hij
    · omega
    · simp [hj1, hj0]
  · simp [hij1]

theorem U_inv_inGRes : bilateralShiftData.inGRes U_inv := by
  show P_half * U_inv - U_inv * P_half ∈ finSuppIdeal
  refine ⟨2, fun i j hij => ?_⟩
  change (P_half * U_inv).val i j - (U_inv * P_half).val i j = 0
  have hL : (P_half * U_inv).val i j = if 0 ≤ i ∧ i + 1 = j then 1 else 0 := by
    change mulFun P_half.val U_inv.val i j = _
    rw [mulFun, finsum_eq_single _ i (fun k hk => by simp [P_half, Ne.symm hk])]
    by_cases hi : 0 ≤ i <;> by_cases hij1 : i + 1 = j <;> simp [P_half, U_inv, hi, hij1]
  have hR : (U_inv * P_half).val i j = if i + 1 = j ∧ 0 ≤ j then 1 else 0 := by
    change mulFun U_inv.val P_half.val i j = _
    rw [mulFun, finsum_eq_single _ j (fun k hk => by simp [P_half, hk])]
    by_cases hij1 : i + 1 = j <;> by_cases hj : 0 ≤ j <;> simp [P_half, U_inv, hij1, hj]
  rw [hL, hR]
  by_cases hij1 : i + 1 = j
  · obtain rfl : j = i + 1 := hij1.symm
    by_cases hi0 : 0 ≤ i <;> by_cases hi1 : 0 ≤ i + 1
    · simp [hi0, hi1]
    · omega
    · have hi_eq : i = -1 := by omega
      subst hi_eq
      norm_num at hij
    · simp [hi0, hi1]
  · simp [hij1]

private lemma q_half_val (i j : ℤ) :
    bilateralShiftData.Q.val i j = if i < 0 ∧ i = j then 1 else 0 := by
  unfold SchattenPeirceData.Q bilateralShiftData
  dsimp only
  change oneFun i j - P_half.val i j = _
  by_cases hi : i < 0 <;> by_cases hij : i = j <;> simp [oneFun, P_half, hi, hij] <;> omega

private lemma puq_shift_val (i j : ℤ) :
    (P_half * U_shift * bilateralShiftData.Q).val i j =
      if i = 0 ∧ j = -1 then 1 else 0 := by
  have h1 : (P_half * U_shift).val i j = if 0 ≤ i ∧ i = j + 1 then 1 else 0 := by
    change mulFun P_half.val U_shift.val i j = _
    rw [mulFun, finsum_eq_single _ i (fun k hk => by simp [P_half, Ne.symm hk])]
    by_cases hi : 0 ≤ i <;> by_cases hij1 : i = j + 1 <;> simp [P_half, U_shift, hi, hij1]
  change mulFun (P_half * U_shift).val bilateralShiftData.Q.val i j = _
  rw [mulFun, finsum_eq_single _ j (fun k hk => by simp [q_half_val, hk])]
  rw [h1, q_half_val]
  by_cases h0 : i = 0 <;> by_cases hm1 : j = -1 <;>
    simp [h0, hm1] <;> omega

private lemma qup_inv_val (i j : ℤ) :
    (bilateralShiftData.Q * U_inv * P_half).val i j =
      if i = -1 ∧ j = 0 then 1 else 0 := by
  have h1 : (bilateralShiftData.Q * U_inv).val i j = if i < 0 ∧ i + 1 = j then 1 else 0 := by
    change mulFun bilateralShiftData.Q.val U_inv.val i j = _
    rw [mulFun, finsum_eq_single _ i (fun k hk => by simp [q_half_val, Ne.symm hk])]
    by_cases hi : i < 0 <;> by_cases hij1 : i + 1 = j <;> simp [q_half_val, U_inv, hi, hij1]
  change mulFun (bilateralShiftData.Q * U_inv).val P_half.val i j = _
  rw [mulFun, finsum_eq_single _ j (fun k hk => by simp [P_half, hk])]
  rw [h1]
  by_cases hm1 : i = -1 <;> by_cases h0 : j = 0 <;>
    simp [P_half, hm1, h0] <;> omega

private lemma puq_inv_eq_zero :
    P_half * U_inv * bilateralShiftData.Q = 0 := by
  ext i j
  have h1 : (P_half * U_inv).val i j = if 0 ≤ i ∧ i + 1 = j then 1 else 0 := by
    change mulFun P_half.val U_inv.val i j = _
    rw [mulFun, finsum_eq_single _ i (fun k hk => by simp [P_half, Ne.symm hk])]
    by_cases hi : 0 ≤ i <;> by_cases hij1 : i + 1 = j <;> simp [P_half, U_inv, hi, hij1]
  change mulFun (P_half * U_inv).val bilateralShiftData.Q.val i j = zeroFun i j
  rw [mulFun, finsum_eq_single _ j (fun k hk => by simp [q_half_val, hk])]
  rw [h1, q_half_val]
  by_cases hi : 0 ≤ i <;> by_cases hj : j < 0 <;> simp [zeroFun, hi, hj]; omega

/-- Exact evaluation of the Schwinger 2-cocycle on the bilateral shift pair `(U_shift, U_inv)`. -/
theorem schwingerCocycle_U_shift_U_inv :
    bilateralShiftData.schwingerCocycle U_shift U_inv = 1 := by
  unfold SchattenPeirceData.schwingerCocycle bilateralShiftData
  dsimp only
  change regTrace ((P_half * U_shift * bilateralShiftData.Q) *
      (bilateralShiftData.Q * U_inv * P_half)) -
    regTrace ((P_half * U_inv * bilateralShiftData.Q) *
      (bilateralShiftData.Q * U_shift * P_half)) = 1
  rw [puq_inv_eq_zero, zero_mul, regTrace.map_zero, sub_zero]
  let E00 : ToeplitzBandOp :=
    (P_half * U_shift * bilateralShiftData.Q) * (bilateralShiftData.Q * U_inv * P_half)
  have hE00_val : ∀ i j : ℤ, E00.val i j = if i = 0 ∧ j = 0 then 1 else 0 := by
    intro i j
    change mulFun (P_half * U_shift * bilateralShiftData.Q).val
      (bilateralShiftData.Q * U_inv * P_half).val i j = _
    rw [mulFun, finsum_eq_single _ (-1 : ℤ) (fun k hk => by rw [puq_shift_val]; simp [hk])]
    rw [puq_shift_val, qup_inv_val]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  have hE00_bnd : ∀ i j : ℤ, (1 : ℕ) ≤ |i| ∨ (1 : ℕ) ≤ |j| → E00.val i j = 0 := by
    intro i j hij
    rw [hE00_val]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj] at hij ⊢
  have hE00_mem : E00 ∈ finSuppIdeal := ⟨1, hE00_bnd⟩
  rw [regTrace_eq_sum_of_mem_finSupp hE00_mem hE00_bnd]
  have hsum : ∑ i ∈ Finset.Icc (-(1 : ℕ) : ℤ) ((1 : ℕ) : ℤ), E00.val i i =
      E00.val 0 0 := by
    refine Finset.sum_eq_single (0 : ℤ) ?_ ?_
    · intro b _ hb0
      rw [hE00_val]
      simp [hb0]
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_Icc]
      omega
  rw [hsum, hE00_val]
  simp

/-- Unconditional proof that `[ω_P] ≠ 0` on `g_res(P_half, finSuppIdeal)`. -/
theorem bilateralShift_schwingerCocycle_not_coboundary :
    ¬ ∃ f : ToeplitzBandOp →+ ℤ, ∀ x y : ToeplitzBandOp,
      bilateralShiftData.inGRes x → bilateralShiftData.inGRes y →
      bilateralShiftData.schwingerCocycle x y = -f (x * y - y * x) := by
  have hcomm : U_shift * U_inv = U_inv * U_shift := by
    rw [U_shift_mul_U_inv, U_inv_mul_U_shift]
  have hne : bilateralShiftData.schwingerCocycle U_shift U_inv ≠ 0 := by
    rw [schwingerCocycle_U_shift_U_inv]
    exact one_ne_zero
  exact bilateralShiftData.schwingerCocycle_not_coboundary_of_commute
    U_shift_inGRes U_inv_inGRes hcomm hne

end BilateralShiftWitness

section HResEmbedding

open scoped InnerProductSpace
open InfoGeometry.Analysis.HilbertSpaceSchattenIdeals

private lemma eq_of_ell2_matrix_entries {T₁ T₂ : Ell2Int →L[ℂ] Ell2Int}
    (h : ∀ i j : ℤ, ⟪ell2Basis i, T₁ (ell2Basis j)⟫_ℂ = ⟪ell2Basis i, T₂ (ell2Basis j)⟫_ℂ) :
    T₁ = T₂ := by
  apply ContinuousLinearMap.ext
  intro x
  have hbasis : ∀ j : ℤ, T₁ (ell2Basis j) = T₂ (ell2Basis j) := fun j => by
    apply ell2Basis.repr.injective
    ext i
    rw [ell2Basis.repr_apply_apply, ell2Basis.repr_apply_apply]
    exact h i j
  have hs₁ := (ell2Basis.hasSum_repr x).mapL T₁
  have hs₂ := (ell2Basis.hasSum_repr x).mapL T₂
  have hfun : (fun i => T₁ (ell2Basis.repr x i • ell2Basis i)) =
      fun i => T₂ (ell2Basis.repr x i • ell2Basis i) := by
    ext i
    simp [map_smul, hbasis i]
  rw [hfun] at hs₁
  exact hs₁.unique hs₂

private lemma inner_shiftPoly_basis (c : ℤ →₀ ℂ) (i j : ℤ) :
    ⟪ell2Basis i, shiftPoly c (ell2Basis j)⟫_ℂ = c (i - j) := by
  unfold shiftPoly
  rw [Finsupp.sum, sum_apply, inner_sum]
  have hterm : ∀ k ∈ c.support,
      ⟪ell2Basis i, (c k • shiftPow k) (ell2Basis j)⟫_ℂ =
        if k = i - j then c (i - j) else 0 := by
    intro k _
    rw [smul_apply, shiftPow_basis, inner_smul_right,
      orthonormal_iff_ite.mp ell2Basis.orthonormal]
    split_ifs with h1 h2
    · have hkd : k = i - j := by omega
      subst hkd; simp
    · exfalso; exact h2 (by omega)
    · exfalso; exact h1 (by omega)
    · simp
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_ite_eq', Finsupp.mem_support_iff, ne_eq]
  split_ifs with h
  · simp [h]
  · simp

private lemma inner_hardy_shiftPoly_basis (cP cN : ℤ →₀ ℂ) (i j : ℤ) :
    ⟪ell2Basis i, (hardyProj * shiftPoly cP + (1 - hardyProj) * shiftPoly cN) (ell2Basis j)⟫_ℂ =
      if 0 ≤ i then cP (i - j) else cN (i - j) := by
  have hPstar : ContinuousLinearMap.adjoint hardyProj = hardyProj :=
    hardyProj_isSelfAdjoint.adjoint_eq
  have hQstar : ContinuousLinearMap.adjoint ((1 : Ell2Int →L[ℂ] Ell2Int) - hardyProj) =
      1 - hardyProj := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPstar]
  rw [add_apply, inner_add_right,
    mul_apply_eq_comp, ← hPstar,
    ContinuousLinearMap.adjoint_inner_right, hPstar, hardyProj_basis,
    mul_apply_eq_comp, ← hQstar,
    ContinuousLinearMap.adjoint_inner_right]
  by_cases hi : 0 ≤ i
  · have hQ0 : ((1 : Ell2Int →L[ℂ] Ell2Int) - hardyProj) (ell2Basis i) = 0 := by
      simp [hardyProj_basis, hi]
    simp [hi, hQ0, inner_shiftPoly_basis]
  · have hQ1 : ((1 : Ell2Int →L[ℂ] Ell2Int) - hardyProj) (ell2Basis i) = ell2Basis i := by
      simp [hardyProj_basis, hi]
    simp [hi, hQ1, inner_shiftPoly_basis]

private lemma inner_rankOne_basis (i₀ j₀ i j : ℤ) :
    ⟪ell2Basis i₀, (InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)) (ell2Basis j₀)⟫_ℂ =
      if i₀ = i ∧ j₀ = j then 1 else 0 := by
  rw [InnerProductSpace.rankOne_apply, inner_smul_right,
    orthonormal_iff_ite.mp ell2Basis.orthonormal,
    orthonormal_iff_ite.mp ell2Basis.orthonormal]
  by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> simp [hi, hj, eq_comm]

private lemma inner_double_sum_rankOne (sI sJ : Finset ℤ) (c : ℤ → ℤ → ℂ) (i₀ j₀ : ℤ) :
    ⟪ell2Basis i₀, (∑ i ∈ sI, ∑ j ∈ sJ,
        c i j • InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)) (ell2Basis j₀)⟫_ℂ =
      if i₀ ∈ sI ∧ j₀ ∈ sJ then c i₀ j₀ else 0 := by
  classical
  simp only [sum_apply, smul_apply,
    inner_sum, inner_smul_right, inner_rankOne_basis]
  have houter : ∀ i ∈ sI,
      (∑ j ∈ sJ, c i j * (if i₀ = i ∧ j₀ = j then (1 : ℂ) else 0)) =
        if i = i₀ ∧ j₀ ∈ sJ then c i₀ j₀ else 0 := by
    intro i _
    by_cases hi : i = i₀
    · subst hi
      have hterm : ∀ j ∈ sJ, c i j * (if i = i ∧ j₀ = j then (1 : ℂ) else 0) =
          if j = j₀ then c i j₀ else 0 := by
        intro j _
        by_cases hj : j = j₀
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      by_cases hj0 : j₀ ∈ sJ <;> simp [hj0]
    · have hzero : ∀ j ∈ sJ, c i j * (if i₀ = i ∧ j₀ = j then (1 : ℂ) else 0) = 0 := by
        intro j _; simp [Ne.symm hi]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp [hi]
  rw [Finset.sum_congr rfl houter]
  by_cases hj0 : j₀ ∈ sJ
  · have hterm2 : ∀ i ∈ sI, (if i = i₀ ∧ j₀ ∈ sJ then c i₀ j₀ else 0) =
        if i = i₀ then c i₀ j₀ else 0 := by
      intro i _; simp [hj0]
    rw [Finset.sum_congr rfl hterm2, Finset.sum_ite_eq']
    by_cases hi0 : i₀ ∈ sI <;> simp [hi0, hj0]
  · simp [hj0]

private lemma opTrace_sum_traceClass {ι : Type*} (s : Finset ι) (f : ι → Ell2Int →L[ℂ] Ell2Int)
    (hf : ∀ i ∈ s, f i ∈ traceClassIdeal Ell2Int) :
    opTrace (∑ i ∈ s, f i) = ∑ i ∈ s, opTrace (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opTrace_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      opTrace_add (hf a (Finset.mem_insert_self a s))
        ((traceClassIdeal Ell2Int).sum_mem fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma opTrace_double_sum_rankOne (sI sJ : Finset ℤ) (c : ℤ → ℤ → ℂ) :
    opTrace (∑ i ∈ sI, ∑ j ∈ sJ,
        c i j • InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)) =
      ∑ i ∈ sI, if i ∈ sJ then c i i else 0 := by
  classical
  rw [opTrace_sum_traceClass _ _ fun i _ =>
    (traceClassIdeal Ell2Int).sum_mem fun j _ =>
      smul_mem_traceClassIdeal _ (rankOne_mem_traceClass _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [opTrace_sum_traceClass _ _ fun j _ =>
    smul_mem_traceClassIdeal _ (rankOne_mem_traceClass _ _)]
  have hterm : ∀ j ∈ sJ,
      opTrace (c i j • InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)) =
        if j = i then c i i else 0 := by
    intro j _
    rw [opTrace_smul, opTrace_rankOne, orthonormal_iff_ite.mp ell2Basis.orthonormal]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

private lemma band_asymp_coeffs (A : ToeplitzBandOp) :
    ∃ (B N : ℕ) (cP cN : ℤ → ℤ),
      (∀ i j : ℤ, (B : ℤ) < |i - j| → A.val i j = 0) ∧
      (∀ d i : ℤ, (N : ℤ) ≤ i → A.val (i + d) i = cP d) ∧
      (∀ d i : ℤ, i ≤ -(N : ℤ) → A.val (i + d) i = cN d) ∧
      (∀ d : ℤ, (B : ℤ) < |d| → cP d = 0 ∧ cN d = 0) := by
  rcases A.property.band with ⟨B, hB⟩
  rcases A.property.toeplitz with ⟨N, cP, cN, hP, hN⟩
  refine ⟨B, N, cP, cN, hB, hP, hN, fun d hd => ?_⟩
  have h1 : A.val ((N : ℤ) + d) (N : ℤ) = 0 :=
    hB _ _ (by simpa [add_sub_cancel_left] using hd)
  have h2 : A.val (-(N : ℤ) + d) (-(N : ℤ)) = 0 :=
    hB _ _ (by simpa [add_sub_cancel_left] using hd)
  rw [hP d (N : ℤ) le_rfl] at h1
  rw [hN d (-(N : ℤ)) le_rfl] at h2
  exact ⟨h1, h2⟩

private noncomputable def bandB (A : ToeplitzBandOp) : ℕ :=
  (band_asymp_coeffs A).choose

private noncomputable def bandN (A : ToeplitzBandOp) : ℕ :=
  (band_asymp_coeffs A).choose_spec.choose

private noncomputable def bandCP (A : ToeplitzBandOp) : ℤ → ℤ :=
  (band_asymp_coeffs A).choose_spec.choose_spec.choose

private noncomputable def bandCN (A : ToeplitzBandOp) : ℤ → ℤ :=
  (band_asymp_coeffs A).choose_spec.choose_spec.choose_spec.choose

private lemma band_spec (A : ToeplitzBandOp) :
    (∀ i j : ℤ, (bandB A : ℤ) < |i - j| → A.val i j = 0) ∧
    (∀ d i : ℤ, (bandN A : ℤ) ≤ i → A.val (i + d) i = bandCP A d) ∧
    (∀ d i : ℤ, i ≤ -(bandN A : ℤ) → A.val (i + d) i = bandCN A d) ∧
    (∀ d : ℤ, (bandB A : ℤ) < |d| → bandCP A d = 0 ∧ bandCN A d = 0) :=
  (band_asymp_coeffs A).choose_spec.choose_spec.choose_spec.choose_spec

private noncomputable def finsuppOfBand (B : ℕ) (c : ℤ → ℤ) : ℤ →₀ ℂ :=
  ∑ d ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Finsupp.single d (c d : ℂ)

private lemma finsuppOfBand_apply {B : ℕ} {c : ℤ → ℤ}
    (hc : ∀ d : ℤ, (B : ℤ) < |d| → c d = 0) (x : ℤ) :
    finsuppOfBand B c x = (c x : ℂ) := by
  classical
  have hsum_apply : ∀ (s : Finset ℤ) (g : ℤ → ℤ →₀ ℂ),
      (∑ d ∈ s, g d) x = ∑ d ∈ s, g d x := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha]
  unfold finsuppOfBand
  rw [hsum_apply]
  have hterm : ∀ d ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
      (Finsupp.single d (c d : ℂ)) x = if d = x then (c x : ℂ) else 0 := by
    intro d _
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hx : x ∈ Finset.Icc (-(B : ℤ)) (B : ℤ)
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    rw [Finset.mem_Icc] at hx
    have hgt : (B : ℤ) < |x| := by
      rcases not_and_or.mp hx with h1 | h2
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs x)
      · exact lt_of_lt_of_le (by linarith) (le_abs_self x)
    simp [hc x hgt]

private noncomputable def toeplitzDiffKernel (A : ToeplitzBandOp) : Ell2Int →L[ℂ] Ell2Int :=
  let M : ℕ := bandN A + bandB A + 1
  let sI : Finset ℤ := Finset.Icc (-(M + bandB A : ℤ)) (M + bandB A : ℤ)
  let sJ : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  ∑ i ∈ sI, ∑ j ∈ sJ,
    (((A.val i j : ℤ) : ℂ) -
      if 0 ≤ i then (bandCP A (i - j) : ℂ) else (bandCN A (i - j) : ℂ)) •
      InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)

private lemma toeplitzDiffKernel_mem_traceClass (A : ToeplitzBandOp) :
    toeplitzDiffKernel A ∈ traceClassIdeal Ell2Int := by
  unfold toeplitzDiffKernel
  refine (traceClassIdeal Ell2Int).sum_mem fun i _ =>
    (traceClassIdeal Ell2Int).sum_mem fun j _ => ?_
  exact smul_mem_traceClassIdeal _ (rankOne_mem_traceClass _ _)

private noncomputable def toeplitzBandHResVal (A : ToeplitzBandOp) : HResAlg :=
  ⟨hardyProj * shiftPoly (finsuppOfBand (bandB A) (bandCP A)) +
      (1 - hardyProj) * shiftPoly (finsuppOfBand (bandB A) (bandCN A)) +
      toeplitzDiffKernel A,
    ⟨finsuppOfBand (bandB A) (bandCP A), finsuppOfBand (bandB A) (bandCN A),
      toeplitzDiffKernel A, toeplitzDiffKernel_mem_traceClass A, rfl⟩⟩

private lemma toeplitzBandHResVal_matrix (A : ToeplitzBandOp) (i₀ j₀ : ℤ) :
    ⟪ell2Basis i₀, (toeplitzBandHResVal A).1 (ell2Basis j₀)⟫_ℂ = (A.val i₀ j₀ : ℂ) := by
  obtain ⟨hB, hP, hN, hBN⟩ := band_spec A
  let M : ℕ := bandN A + bandB A + 1
  let sI : Finset ℤ := Finset.Icc (-(M + bandB A : ℤ)) (M + bandB A : ℤ)
  let sJ : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hP0 : finsuppOfBand (bandB A) (bandCP A) (i₀ - j₀) = (bandCP A (i₀ - j₀) : ℂ) :=
    finsuppOfBand_apply (fun d hd => (hBN d hd).1) (i₀ - j₀)
  have hN0 : finsuppOfBand (bandB A) (bandCN A) (i₀ - j₀) = (bandCN A (i₀ - j₀) : ℂ) :=
    finsuppOfBand_apply (fun d hd => (hBN d hd).2) (i₀ - j₀)
  change ⟪ell2Basis i₀, (hardyProj * shiftPoly (finsuppOfBand (bandB A) (bandCP A)) +
      (1 - hardyProj) * shiftPoly (finsuppOfBand (bandB A) (bandCN A)) +
      toeplitzDiffKernel A) (ell2Basis j₀)⟫_ℂ = (A.val i₀ j₀ : ℂ)
  rw [add_apply, inner_add_right, inner_hardy_shiftPoly_basis, hP0, hN0]
  have hK_inner : ⟪ell2Basis i₀, toeplitzDiffKernel A (ell2Basis j₀)⟫_ℂ =
      if i₀ ∈ sI ∧ j₀ ∈ sJ then
        ((A.val i₀ j₀ : ℤ) : ℂ) -
          if 0 ≤ i₀ then (bandCP A (i₀ - j₀) : ℂ) else (bandCN A (i₀ - j₀) : ℂ)
      else 0 :=
    inner_double_sum_rankOne sI sJ
      (fun i j => ((A.val i j : ℤ) : ℂ) -
        if 0 ≤ i then (bandCP A (i - j) : ℂ) else (bandCN A (i - j) : ℂ))
      i₀ j₀
  rw [hK_inner]
  by_cases hmem : i₀ ∈ sI ∧ j₀ ∈ sJ
  · simp only [hmem, and_self, ↓reduceIte]
    by_cases hi0 : 0 ≤ i₀ <;> simp [hi0]
  · simp only [hmem, ↓reduceIte, add_zero]
    by_cases hband : (bandB A : ℤ) < |i₀ - j₀|
    · rw [hB i₀ j₀ hband, (hBN _ hband).1, (hBN _ hband).2]
      by_cases hi0 : 0 ≤ i₀ <;> simp [hi0]
    · have hle : |i₀ - j₀| ≤ (bandB A : ℤ) := not_lt.mp hband
      have hj_not : j₀ ∉ sJ := by
        intro hj_mem
        apply hmem
        refine ⟨?_, hj_mem⟩
        dsimp only [sI, sJ] at hj_mem ⊢
        rw [Finset.mem_Icc] at hj_mem ⊢
        have hb1 : -(bandB A : ℤ) ≤ i₀ - j₀ ∧ i₀ - j₀ ≤ (bandB A : ℤ) := abs_le.mp hle
        constructor <;> linarith
      dsimp only [sJ] at hj_not
      rw [Finset.mem_Icc] at hj_not
      rcases not_and_or.mp hj_not with hlt | hgt
      · have hjN : j₀ ≤ -(bandN A : ℤ) := by dsimp only [M] at hlt; omega
        have hi_neg : ¬ (0 ≤ i₀) := by
          have hb1 : i₀ - j₀ ≤ (bandB A : ℤ) := (abs_le.mp hle).2
          dsimp only [M] at hlt; omega
        have hval := hN (i₀ - j₀) j₀ hjN
        rw [add_sub_cancel] at hval
        simp [hi_neg, hval]
      · have hjN : (bandN A : ℤ) ≤ j₀ := by dsimp only [M] at hgt; omega
        have hi_pos : 0 ≤ i₀ := by
          have hb1 : -(bandB A : ℤ) ≤ i₀ - j₀ := (abs_le.mp hle).1
          dsimp only [M] at hgt; omega
        have hval := hP (i₀ - j₀) j₀ hjN
        rw [add_sub_cancel] at hval
        simp [hi_pos, hval]

private lemma mul_matrix_entries {T₁ T₂ : Ell2Int →L[ℂ] Ell2Int} (A₁ A₂ : ToeplitzBandOp)
    (h1 : ∀ i j : ℤ, ⟪ell2Basis i, T₁ (ell2Basis j)⟫_ℂ = (A₁.val i j : ℂ))
    (h2 : ∀ i j : ℤ, ⟪ell2Basis i, T₂ (ell2Basis j)⟫_ℂ = (A₂.val i j : ℂ))
    (i j : ℤ) :
    ⟪ell2Basis i, (T₁ * T₂) (ell2Basis j)⟫_ℂ = ((A₁ * A₂).val i j : ℂ) := by
  have hparse := ell2Basis.hasSum_inner_mul_inner
    (ContinuousLinearMap.adjoint T₁ (ell2Basis i)) (T₂ (ell2Basis j))
  have hL : ⟪ContinuousLinearMap.adjoint T₁ (ell2Basis i), T₂ (ell2Basis j)⟫_ℂ =
      ⟪ell2Basis i, (T₁ * T₂) (ell2Basis j)⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
  rw [hL] at hparse
  have hfun : (fun k : ℤ =>
      ⟪ContinuousLinearMap.adjoint T₁ (ell2Basis i), ell2Basis k⟫_ℂ *
        ⟪ell2Basis k, T₂ (ell2Basis j)⟫_ℂ) =
      fun k : ℤ => (A₁.val i k : ℂ) * (A₂.val k j : ℂ) := by
    ext k
    rw [ContinuousLinearMap.adjoint_inner_left, h1 i k, h2 k j]
  rw [hfun] at hparse
  rcases A₂.property.band with ⟨BB, hBB⟩
  have hzero : ∀ k ∉ Finset.Icc (j - (BB : ℤ)) (j + (BB : ℤ)),
      (A₁.val i k : ℂ) * (A₂.val k j : ℂ) = 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hgt : (BB : ℤ) < |k - j| := by
      rcases not_and_or.mp hk with hlt | hlt
      · have : (BB : ℤ) < j - k := by linarith
        rw [← abs_neg]; exact lt_of_lt_of_le (by linarith) (le_abs_self (-(k - j)))
      · exact lt_of_lt_of_le (by linarith) (le_abs_self (k - j))
    rw [hBB k j hgt]
    simp
  have heq_C : ⟪ell2Basis i, (T₁ * T₂) (ell2Basis j)⟫_ℂ =
      ∑ k ∈ Finset.Icc (j - (BB : ℤ)) (j + (BB : ℤ)), (A₁.val i k : ℂ) * (A₂.val k j : ℂ) := by
    rw [← hparse.tsum_eq, tsum_eq_sum hzero]
  rw [heq_C, mul_val, mulFun_eq_sum_right hBB i j]
  push_cast
  rfl

/-- Explicit faithful ring homomorphism `ToeplitzBandOp →+* HResAlg` embedding the
combinatorial band-limited Toeplitz algebra into the genuine `ℓ²(ℤ, ℂ)` operator algebra
`HResAlg`, mapping `P_half ↦ hardyInHRes`, `U_shift ↦ shiftInHRes`, `U_inv ↦ shiftInvInHRes`,
and `finSuppIdeal` into `hresI1 ⊆ traceClassIdeal Ell2Int`. -/
noncomputable def toeplitzBandToHResAlg : ToeplitzBandOp →+* HResAlg where
  toFun := toeplitzBandHResVal
  map_one' := by
    apply Subtype.ext
    apply eq_of_ell2_matrix_entries
    intro i j
    rw [toeplitzBandHResVal_matrix]
    change (oneFun i j : ℂ) = ⟪ell2Basis i, (1 : Ell2Int →L[ℂ] Ell2Int) (ell2Basis j)⟫_ℂ
    rw [one_apply_eq_self, orthonormal_iff_ite.mp ell2Basis.orthonormal]
    by_cases hij : i = j <;> simp [oneFun, hij]
  map_mul' A B := by
    apply Subtype.ext
    apply eq_of_ell2_matrix_entries
    intro i j
    rw [toeplitzBandHResVal_matrix]
    exact (mul_matrix_entries A B (toeplitzBandHResVal_matrix A)
      (toeplitzBandHResVal_matrix B) i j).symm
  map_zero' := by
    apply Subtype.ext
    apply eq_of_ell2_matrix_entries
    intro i j
    rw [toeplitzBandHResVal_matrix]
    simp
  map_add' A B := by
    apply Subtype.ext
    apply eq_of_ell2_matrix_entries
    intro i j
    rw [toeplitzBandHResVal_matrix]
    change ((A.val i j + B.val i j : ℤ) : ℂ) =
      ⟪ell2Basis i, ((toeplitzBandHResVal A).1 + (toeplitzBandHResVal B).1) (ell2Basis j)⟫_ℂ
    rw [add_apply, inner_add_right,
      toeplitzBandHResVal_matrix, toeplitzBandHResVal_matrix]
    push_cast
    rfl

theorem toeplitzBandToHResAlg_injective : Function.Injective toeplitzBandToHResAlg := by
  intro A B hAB
  ext i j
  have hmat := congrArg (fun T : HResAlg => ⟪ell2Basis i, T.1 (ell2Basis j)⟫_ℂ) hAB
  change ⟪ell2Basis i, (toeplitzBandHResVal A).1 (ell2Basis j)⟫_ℂ =
    ⟪ell2Basis i, (toeplitzBandHResVal B).1 (ell2Basis j)⟫_ℂ at hmat
  rw [toeplitzBandHResVal_matrix, toeplitzBandHResVal_matrix] at hmat
  exact Int.cast_injective hmat

@[simp]
theorem toeplitzBandToHResAlg_P_half : toeplitzBandToHResAlg P_half = hardyInHRes := by
  apply Subtype.ext
  apply eq_of_ell2_matrix_entries
  intro i j
  change ⟪ell2Basis i, (toeplitzBandHResVal P_half).1 (ell2Basis j)⟫_ℂ =
    ⟪ell2Basis i, hardyProj (ell2Basis j)⟫_ℂ
  rw [toeplitzBandHResVal_matrix, hardyProj_basis]
  by_cases hj : 0 ≤ j
  · simp only [hj, ↓reduceIte, orthonormal_iff_ite.mp ell2Basis.orthonormal]
    by_cases hij : i = j <;> simp [P_half, hij, hj]
  · simp only [hj, ↓reduceIte, inner_zero_right]
    by_cases hij : i = j
    · subst hij; simp [P_half, hj]
    · simp [P_half, hij]

@[simp]
theorem toeplitzBandToHResAlg_U_shift : toeplitzBandToHResAlg U_shift = shiftInHRes := by
  apply Subtype.ext
  apply eq_of_ell2_matrix_entries
  intro i j
  change ⟪ell2Basis i, (toeplitzBandHResVal U_shift).1 (ell2Basis j)⟫_ℂ =
    ⟪ell2Basis i, shiftOp (ell2Basis j)⟫_ℂ
  rw [toeplitzBandHResVal_matrix, shiftOp, shiftPow_basis,
    orthonormal_iff_ite.mp ell2Basis.orthonormal]
  by_cases hij : i = j + 1 <;> simp [U_shift, hij]

@[simp]
theorem toeplitzBandToHResAlg_U_inv : toeplitzBandToHResAlg U_inv = shiftInvInHRes := by
  apply Subtype.ext
  apply eq_of_ell2_matrix_entries
  intro i j
  change ⟪ell2Basis i, (toeplitzBandHResVal U_inv).1 (ell2Basis j)⟫_ℂ =
    ⟪ell2Basis i, ContinuousLinearMap.adjoint shiftOp (ell2Basis j)⟫_ℂ
  rw [toeplitzBandHResVal_matrix, shiftOp, shiftPow_adjoint, shiftPow_basis,
    orthonormal_iff_ite.mp ell2Basis.orthonormal]
  by_cases hij : i + 1 = j
  · have h' : i = j + -1 := by omega
    simp [U_inv, h']
  · have h' : i ≠ j + -1 := by omega
    simp [U_inv, hij, h']

theorem toeplitzBandToHResAlg_mem_hresI1 {K : ToeplitzBandOp} (hK : K ∈ finSuppIdeal) :
    toeplitzBandToHResAlg K ∈ hresI1 := by
  rcases hK with ⟨N, hN⟩
  change (toeplitzBandHResVal K).1 ∈ traceClassIdeal Ell2Int
  let sN : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let S : Ell2Int →L[ℂ] Ell2Int :=
    ∑ i ∈ sN, ∑ j ∈ sN,
      (K.val i j : ℂ) • InnerProductSpace.rankOne ℂ (ell2Basis i) (ell2Basis j)
  have hS : S ∈ traceClassIdeal Ell2Int :=
    (traceClassIdeal Ell2Int).sum_mem fun i _ =>
      (traceClassIdeal Ell2Int).sum_mem fun j _ =>
        smul_mem_traceClassIdeal _ (rankOne_mem_traceClass _ _)
  have heq : (toeplitzBandHResVal K).1 = S := by
    apply eq_of_ell2_matrix_entries
    intro i₀ j₀
    rw [toeplitzBandHResVal_matrix]
    dsimp only [S]
    rw [inner_double_sum_rankOne sN sN (fun i j => (K.val i j : ℂ)) i₀ j₀]
    by_cases hmem : i₀ ∈ sN ∧ j₀ ∈ sN
    · simp [hmem]
    · simp only [hmem, ↓reduceIte]
      rcases not_and_or.mp hmem with hi0 | hj0
      · dsimp only [sN] at hi0; rw [Finset.mem_Icc] at hi0
        have hN_i : (N : ℤ) ≤ |i₀| := by
          rcases not_and_or.mp hi0 with h1 | h2
          · exact le_trans (by omega) (neg_le_abs i₀)
          · exact le_trans (by omega) (le_abs_self i₀)
        simp [hN i₀ j₀ (Or.inl hN_i)]
      · dsimp only [sN] at hj0; rw [Finset.mem_Icc] at hj0
        have hN_j : (N : ℤ) ≤ |j₀| := by
          rcases not_and_or.mp hj0 with h1 | h2
          · exact le_trans (by omega) (neg_le_abs j₀)
          · exact le_trans (by omega) (le_abs_self j₀)
        simp [hN i₀ j₀ (Or.inr hN_j)]
  rw [heq]
  exact hS

theorem toeplitzBandToHResAlg_P_half_not_mem_hresI2 :
    toeplitzBandToHResAlg P_half ∉ hresI2 := by
  rw [toeplitzBandToHResAlg_P_half]
  exact hardyProj_not_mem_hs

theorem toeplitzBandToHResAlg_one_not_mem_hresI2 :
    toeplitzBandToHResAlg 1 ∉ hresI2 := by
  rw [map_one]
  intro h1
  have hP := isHilbertSchmidt_mul_left hardyProj h1
  change IsHilbertSchmidt (hardyProj * (1 : Ell2Int →L[ℂ] Ell2Int)) at hP
  rw [mul_one] at hP
  exact hardyProj_not_mem_hs hP

theorem toeplitzBandToHResAlg_U_shift_not_mem_hresI2 :
    toeplitzBandToHResAlg U_shift ∉ hresI2 := by
  rw [toeplitzBandToHResAlg_U_shift]
  intro hU
  have h1 := isHilbertSchmidt_mul_right (ContinuousLinearMap.adjoint shiftOp) hU
  change IsHilbertSchmidt (shiftOp * ContinuousLinearMap.adjoint shiftOp) at h1
  have hunit : shiftOp * ContinuousLinearMap.adjoint shiftOp = 1 := by
    rw [shiftOp, shiftPow_adjoint, ← shiftPow_add, add_neg_cancel, shiftPow_zero]
  rw [hunit] at h1
  have hP := isHilbertSchmidt_mul_left hardyProj h1
  rw [mul_one] at hP
  exact hardyProj_not_mem_hs hP

theorem toeplitzBandToHResAlg_U_inv_not_mem_hresI2 :
    toeplitzBandToHResAlg U_inv ∉ hresI2 := by
  rw [toeplitzBandToHResAlg_U_inv]
  intro hU
  have h1 := isHilbertSchmidt_mul_right shiftOp hU
  change IsHilbertSchmidt (ContinuousLinearMap.adjoint shiftOp * shiftOp) at h1
  have hunit : ContinuousLinearMap.adjoint shiftOp * shiftOp = 1 := by
    rw [shiftOp, shiftPow_adjoint, ← shiftPow_add, neg_add_cancel, shiftPow_zero]
  rw [hunit] at h1
  have hP := isHilbertSchmidt_mul_left hardyProj h1
  rw [mul_one] at hP
  exact hardyProj_not_mem_hs hP

theorem toeplitzBandToHResAlg_regTrace (A : ToeplitzBandOp) :
    renormTrace (toeplitzBandToHResAlg A) = Int.castRingHom ℂ (regTrace A) := by
  obtain ⟨_, hP, hN, _⟩ := band_spec A
  let M : ℕ := bandN A + bandB A + 1
  let sI : Finset ℤ := Finset.Icc (-(M + bandB A : ℤ)) (M + bandB A : ℤ)
  let sJ : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  change renormTrace (toeplitzBandHResVal A) = (regTrace A : ℂ)
  rw [renormTrace_eq_opTrace_of_decomp (finsuppOfBand (bandB A) (bandCP A))
    (finsuppOfBand (bandB A) (bandCN A)) (toeplitzDiffKernel_mem_traceClass A) _ rfl]
  have hdp : diagPos A = bandCP A 0 := diagPos_unique (N := bandN A) fun i hi => by
    simpa using hP 0 i hi
  have hdn : diagNeg A = bandCN A 0 := diagNeg_unique (N := bandN A) fun i hi => by
    simpa using hN 0 i hi
  unfold toeplitzDiffKernel
  rw [opTrace_double_sum_rankOne sI sJ]
  have hsub : sJ ⊆ sI := by
    intro i hi
    dsimp only [sI, sJ] at hi ⊢
    rw [Finset.mem_Icc] at hi ⊢
    constructor <;> linarith
  have hsum_op :
      (∑ i ∈ sI, if i ∈ sJ then
          (((A.val i i : ℤ) : ℂ) -
            if 0 ≤ i then (bandCP A (i - i) : ℂ) else (bandCN A (i - i) : ℂ))
        else 0) = ∑ i ∈ sJ, (regDiag A i : ℂ) := by
    have hdiag : ∀ i ∈ sJ,
        (((A.val i i : ℤ) : ℂ) -
          if 0 ≤ i then (bandCP A (i - i) : ℂ) else (bandCN A (i - i) : ℂ)) =
          (regDiag A i : ℂ) := by
      intro i _
      simp only [sub_self, regDiag, hdp, hdn]
      by_cases hi : 0 ≤ i <;> simp [hi]
    rw [← Finset.sum_filter]
    have hfilt : sI.filter (· ∈ sJ) = sJ := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub h, h⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl hdiag
  rw [hsum_op]
  have hreg_eq : regTrace A = ∑ i ∈ sJ, regDiag A i := by
    change ∑ᶠ i : ℤ, regDiag A i = ∑ i ∈ sJ, regDiag A i
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    rw [Finset.mem_coe]
    dsimp only [sJ]
    rw [Finset.mem_Icc]
    by_contra hnot
    have hzero : regDiag A i = 0 := by
      unfold regDiag
      rcases not_and_or.mp hnot with hlt | hgt
      · have hiN : i ≤ -(bandN A : ℤ) := by dsimp only [M] at hlt; omega
        have hneg : ¬ (0 ≤ i) := by dsimp only [M] at hlt; omega
        simp only [hneg, ↓reduceIte, hdn]
        have hval := hN 0 i hiN
        rw [add_zero] at hval
        rw [hval, sub_self]
      · have hiN : (bandN A : ℤ) ≤ i := by dsimp only [M] at hgt; omega
        have hpos : 0 ≤ i := by dsimp only [M] at hgt; omega
        simp only [hpos, ↓reduceIte, hdp]
        have hval := hP 0 i hiN
        rw [add_zero] at hval
        rw [hval, sub_self]
    exact hi hzero
  rw [hreg_eq]
  push_cast
  rfl

/-- `toeplitzBandToHResAlg` preserves the Schwinger 2-cocycle identically via `Int.castRingHom ℂ`. -/
theorem toeplitzBandToHResAlg_schwingerCocycle (x y : ToeplitzBandOp) :
    ell2IntSchattenPeirceData.schwingerCocycle
        (toeplitzBandToHResAlg x) (toeplitzBandToHResAlg y) =
      Int.castRingHom ℂ (bilateralShiftData.schwingerCocycle x y) := by
  unfold SchattenPeirceData.schwingerCocycle
  change renormTrace ((hardyInHRes * toeplitzBandToHResAlg x * ell2IntSchattenPeirceData.Q) *
      (ell2IntSchattenPeirceData.Q * toeplitzBandToHResAlg y * hardyInHRes)) -
    renormTrace ((hardyInHRes * toeplitzBandToHResAlg y * ell2IntSchattenPeirceData.Q) *
      (ell2IntSchattenPeirceData.Q * toeplitzBandToHResAlg x * hardyInHRes)) =
    Int.castRingHom ℂ (regTrace ((P_half * x * bilateralShiftData.Q) *
      (bilateralShiftData.Q * y * P_half)) -
      regTrace ((P_half * y * bilateralShiftData.Q) *
      (bilateralShiftData.Q * x * P_half)))
  have hQ : ell2IntSchattenPeirceData.Q = toeplitzBandToHResAlg bilateralShiftData.Q := by
    change 1 - hardyInHRes = toeplitzBandToHResAlg (1 - P_half)
    rw [map_sub, map_one, toeplitzBandToHResAlg_P_half]
  rw [← toeplitzBandToHResAlg_P_half, hQ]
  simp only [← map_mul, toeplitzBandToHResAlg_regTrace, map_sub]

end HResEmbedding

end InfoGeometry.Canonical.BilateralShiftSchwingerWitness
