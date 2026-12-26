/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.ProjectiveTensorHeightAndPrimeFamily
import InfoGeometry.Arithmetic.ERHArithmeticTensor.PrimeDivisibilityAndVandermonde
import InfoGeometry.Arithmetic.ERHArithmeticTensor.EuclideanArithmeticTensorTriangle
import InfoGeometry.Spectral.MatrixCutPrice
import Mathlib.Combinatorics.Matroid.IndepAxioms
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear Code, Matroid/Determinant, and Adelic Transfer Bridge

Implements Milestone M3 bridging exact-price linear codes via moving cuts, representable
column matroids and `k × k` determinant basis minors, and `ℚ(√2)` / `y^2 = x` branched-sheet
adelic trace transfer onto all three `ERHArithmeticTensor` owner modules:

1. **Exact-Price Linear Codes via Moving Cuts**:
   - Models an `[n, k]` linear code over a field `F` by a generator matrix
     `G : Matrix (Fin k) (Fin n) F`.
   - Defines `cutLeft G S` and `cutRight G S` for any column bipartition `S : Finset (Fin n)`,
     proving `movingCut_rank_sum_ge : G.rank ≤ (cutLeft G S).rank + (cutRight G S).rank`
     and translating cut ranks into `MatrixCutPrice.matrixPrice` bounds via `matrixPrice_eq_rank`.
2. **Matroid / Determinant Basis-Score Worth**:
   - Defines `hasBasisMinor` with explicit `B.equivFinOfCardEq hB` reindexing so `Matrix.det`
     is well-typed on `Matrix (Fin k) (Fin k) F`.
   - Proves `hasBasisMinor_rank_eq` and `basisMinor_matrixPrice_eq`.
   - Constructs `colMatroid G : Matroid (Fin n)` via `IndepMatroid.ofFinite`, proving every
     base has cardinality `G.rank`, `(colMatroid G).eRank = G.rank`, and
     `hasBasisMinor G B hB ↔ (colMatroid G).IsBase (B : Set (Fin n))`.
3. **Adelic Trace-Multiplier Transfer & Two-Sheet Polynomial Cover**:
   - Defines `QuadraticSqrt2` (`CommRing`, `conj`, `trace`, `norm`, `embFront`, `embBack`) with
     explicit non-trivial inhabitant `fundamentalUnit`, proves `adelic_trace_multiplier_transfer`,
     and isolates front/back faces.
   - Defines `BranchedSheetPoly` with explicit non-trivial inhabitant `sampleBranchedSheetPoly`
     and proves `y^2 = x` two-sheet trace/difference recovery and branch collapse.
4. **Joint ERHArithmeticTensor Bridges**:
   - Explicitly bridges onto `ProjectiveTensorHeightAndPrimeFamily`,
     `PrimeDivisibilityAndVandermonde`, and `EuclideanArithmeticTensorTriangle`.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge

open scoped BigOperators Matrix
open InfoGeometry.Arithmetic.ERHArithmeticTensor
open InfoGeometry.Geometry.PlanarMeanWidth
open InfoGeometry.Spectral.MatrixCutPrice
open InfoGeometry.Canonical.VandermondeExclusionBridge
open Module

/-! ## 1. Exact-Price Linear Codes via Moving Cuts -/

/-- Left moving-cut submatrix of an `[n, k]` linear code generator matrix `G` along `S`. -/
def cutLeft {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    Matrix (Fin k) {j : Fin n // j ∈ S} F :=
  G.submatrix id Subtype.val

/-- Right moving-cut submatrix of an `[n, k]` linear code generator matrix `G` along `Sᶜ`. -/
def cutRight {F : Type*} {k n : ℕ} (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    Matrix (Fin k) {j : Fin n // j ∉ S} F :=
  G.submatrix id Subtype.val

/-- Moving-cut rank subadditivity for any `[n, k]` linear code generator matrix `G` over a field:
`G.rank ≤ (cutLeft G S).rank + (cutRight G S).rank`. -/
theorem movingCut_rank_sum_ge {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    G.rank ≤ (cutLeft G S).rank + (cutRight G S).rank := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    Matrix.rank_eq_finrank_span_cols]
  have hspan_le :
      Submodule.span F (Set.range G.col) ≤
        Submodule.span F (Set.range (cutLeft G S).col) ⊔
          Submodule.span F (Set.range (cutRight G S).col) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j, rfl⟩
    by_cases hj : j ∈ S
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (Submodule.span F (Set.range (cutLeft G S).col))
    (Submodule.span F (Set.range (cutRight G S).col))
  have hle := Submodule.finrank_mono hspan_le
  omega

/-- Exact `MatrixCutPrice.matrixPrice` evaluation for a full-row-rank `[n, k]` code `G`. -/
theorem code_matrixPrice_eq {F : Type*} [Field F] {k n : ℕ}
    (c : ℝ) (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) :
    matrixPrice c G = c * Real.logb 2 (k : ℝ) := by
  rw [matrixPrice_eq_rank, hG]

/-- Left moving-cut price is bounded above by the full code price for `c ≥ 0`. -/
theorem cutLeft_matrixPrice_le {F : Type*} [Field F] {k n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    matrixPrice c (cutLeft G S) ≤ matrixPrice c G := by
  by_cases h0 : (cutLeft G S).rank = 0
  · rw [matrixPrice_eq_rank, h0, Nat.cast_zero, Real.logb_zero, mul_zero]
    exact matrixPrice_nonneg hc G
  · have hpos : (0 : ℝ) < ((cutLeft G S).rank : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hrank : ((cutLeft G S).rank : ℝ) ≤ (G.rank : ℝ) := by
      exact_mod_cast Matrix.rank_submatrix_le G id Subtype.val
    rw [matrixPrice_eq_rank, matrixPrice_eq_rank]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hpos hrank) hc

/-- Right moving-cut price is bounded above by the full code price for `c ≥ 0`. -/
theorem cutRight_matrixPrice_le {F : Type*} [Field F] {k n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n)) :
    matrixPrice c (cutRight G S) ≤ matrixPrice c G := by
  by_cases h0 : (cutRight G S).rank = 0
  · rw [matrixPrice_eq_rank, h0, Nat.cast_zero, Real.logb_zero, mul_zero]
    exact matrixPrice_nonneg hc G
  · have hpos : (0 : ℝ) < ((cutRight G S).rank : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    have hrank : ((cutRight G S).rank : ℝ) ≤ (G.rank : ℝ) := by
      exact_mod_cast Matrix.rank_submatrix_le G id Subtype.val
    rw [matrixPrice_eq_rank, matrixPrice_eq_rank]
    exact mul_le_mul_of_nonneg_left
      (Real.logb_le_logb_of_le (by norm_num) hpos hrank) hc

/-- Moving-cut `matrixPrice` logarithmic upper bound when `0 < G.rank`. -/
theorem movingCut_matrixPrice_log_bound {F : Type*} [Field F] {k n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (G : Matrix (Fin k) (Fin n) F) (hpos : 0 < G.rank)
    (S : Finset (Fin n)) :
    matrixPrice c G ≤ c * Real.logb 2 (((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ)) := by
  rw [matrixPrice_eq_rank]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have hGpos : (0 : ℝ) < (G.rank : ℝ) := by exact_mod_cast hpos
  have hsum : (G.rank : ℝ) ≤ ((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ) := by
    exact_mod_cast movingCut_rank_sum_ge G S
  exact Real.logb_le_logb_of_le (by norm_num) hGpos hsum

private lemma real_add_le_mul_of_two_le {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a + b ≤ a * b := by
  have ha0 : 0 ≤ a := le_trans (by norm_num) ha
  have hb0 : 0 ≤ b := le_trans (by norm_num) hb
  have h1 : a ≤ a * (b / 2) := by
    calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (b / 2) := mul_le_mul_of_nonneg_left ((one_le_div (by norm_num)).mpr hb) ha0
  have h2 : b ≤ (a / 2) * b := by
    calc b = 1 * b := (one_mul b).symm
      _ ≤ (a / 2) * b := mul_le_mul_of_nonneg_right ((one_le_div (by norm_num)).mpr ha) hb0
  calc a + b ≤ a * (b / 2) + (a / 2) * b := add_le_add h1 h2
    _ = a * b := by ring

/-- When both cut ranks are at least `2`, `matrixPrice c G` is bounded by the sum of the two
moving-cut prices. -/
theorem movingCut_matrixPrice_add_le_of_two_le {F : Type*} [Field F] {k n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (G : Matrix (Fin k) (Fin n) F) (S : Finset (Fin n))
    (hL : 2 ≤ (cutLeft G S).rank) (hR : 2 ≤ (cutRight G S).rank) :
    matrixPrice c G ≤ matrixPrice c (cutLeft G S) + matrixPrice c (cutRight G S) := by
  have hGpos : 0 < G.rank := by
    by_contra h0
    have hG0 : G.rank = 0 := Nat.eq_zero_of_not_pos h0
    have hle : (cutLeft G S).rank ≤ G.rank := Matrix.rank_submatrix_le G id Subtype.val
    omega
  have hlog_bound := movingCut_matrixPrice_log_bound hc G hGpos S
  have hLreal : (2 : ℝ) ≤ ((cutLeft G S).rank : ℝ) := by exact_mod_cast hL
  have hRreal : (2 : ℝ) ≤ ((cutRight G S).rank : ℝ) := by exact_mod_cast hR
  have hLpos : (0 : ℝ) < ((cutLeft G S).rank : ℝ) := lt_of_lt_of_le (by norm_num) hLreal
  have hRpos : (0 : ℝ) < ((cutRight G S).rank : ℝ) := lt_of_lt_of_le (by norm_num) hRreal
  have hadd_mul :
      ((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ) ≤
        ((cutLeft G S).rank : ℝ) * ((cutRight G S).rank : ℝ) :=
    real_add_le_mul_of_two_le hLreal hRreal
  have hsum_pos : (0 : ℝ) < ((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ) :=
    add_pos hLpos hRpos
  have hlog_prod :
      Real.logb 2 (((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ)) ≤
        Real.logb 2 ((cutLeft G S).rank : ℝ) + Real.logb 2 ((cutRight G S).rank : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hsum_pos hadd_mul
    rw [Real.logb_mul hLpos.ne' hRpos.ne'] at h1
    exact h1
  calc
    matrixPrice c G
        ≤ c * Real.logb 2 (((cutLeft G S).rank : ℝ) + ((cutRight G S).rank : ℝ)) := hlog_bound
    _ ≤ c * (Real.logb 2 ((cutLeft G S).rank : ℝ) + Real.logb 2 ((cutRight G S).rank : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_prod hc
    _ = matrixPrice c (cutLeft G S) + matrixPrice c (cutRight G S) := by
        rw [matrixPrice_eq_rank, matrixPrice_eq_rank, mul_add]

/-! ## 2. Matroid / Determinant Basis-Score Worth -/

/-- Explicit `k × k` minor of `G : Matrix (Fin k) (Fin n) F` indexed by `B : Finset (Fin n)`
using the reindexing equivalence `B.equivFinOfCardEq hB`. -/
def basisMinorMatrix {F : Type*} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (B : Finset (Fin n)) (hB : B.card = k) :
    Matrix (Fin k) (Fin k) F :=
  let e := B.equivFinOfCardEq hB
  G.submatrix id (fun j : Fin k => (e.symm j).1)

/-- `B : Finset (Fin n)` (`B.card = k`) forms an invertible `k × k` basis minor of `G` when its
reindexed square minor has nonzero determinant. -/
def hasBasisMinor {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (B : Finset (Fin n)) (hB : B.card = k) : Prop :=
  (basisMinorMatrix G B hB).det ≠ 0

/-- Existence of a `k × k` basis minor forces `G.rank = k`. -/
theorem hasBasisMinor_rank_eq {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (B : Finset (Fin n)) (hB : B.card = k)
    (hMinor : hasBasisMinor G B hB) :
    G.rank = k := by
  have hminor_rank : (basisMinorMatrix G B hB).rank = k := by
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hMinor
  have hle : (basisMinorMatrix G B hB).rank ≤ G.rank :=
    Matrix.rank_submatrix_le G id (fun j : Fin k => ((B.equivFinOfCardEq hB).symm j).1)
  have hge : G.rank ≤ k := Matrix.rank_le_height G
  omega

/-- Exact `MatrixCutPrice.matrixPrice` of an invertible `k × k` basis minor. -/
theorem basisMinor_matrixPrice_eq {F : Type*} [Field F] {k n : ℕ}
    (c : ℝ) (G : Matrix (Fin k) (Fin n) F) (B : Finset (Fin n)) (hB : B.card = k)
    (hMinor : hasBasisMinor G B hB) :
    matrixPrice c (basisMinorMatrix G B hB) = c * Real.logb 2 (k : ℝ) := by
  rw [matrixPrice_eq_rank, Matrix.rank_of_det_ne_zero hMinor, Fintype.card_fin]

/-- Column linear-independence predicate on `Set (Fin n)` for `G : Matrix (Fin k) (Fin n) F`. -/
def colIndep {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Set (Fin n)) : Prop :=
  LinearIndepOn F G.col I

private lemma finrank_span_image_eq_ncard {F : Type*} [Field F] {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) F} {I : Set (Fin n)} (hI : colIndep G I) :
    Module.finrank F (Submodule.span F (G.col '' I)) = I.ncard := by
  let : Fintype I := (Set.toFinite I).fintype
  have hcard : Fintype.card I = I.ncard := (Nat.card_eq_fintype_card (α := I)).symm
  have himg : G.col '' I = Set.range (fun x : I => G.col x.1) := by
    ext v
    simp [Set.mem_image, Set.mem_range]
  rw [himg, finrank_span_eq_card hI, hcard]

private lemma colIndep_aug {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    ∀ ⦃I J : Set (Fin n)⦄, colIndep G I → colIndep G J → I.ncard < J.ncard →
      ∃ e ∈ J, e ∉ I ∧ colIndep G (insert e I) := by
  intro I J hI hJ hIJ
  by_contra hno
  push Not at hno
  have hsub : Submodule.span F (G.col '' J) ≤ Submodule.span F (G.col '' I) := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j, hj, rfl⟩
    by_cases hjI : j ∈ I
    · exact Submodule.subset_span ⟨j, hjI, rfl⟩
    · by_contra hnot
      exact hno j hj hjI (hI.insert hnot)
  have hfin_I : Module.finrank F (Submodule.span F (G.col '' I)) = I.ncard :=
    finrank_span_image_eq_ncard hI
  have hfin_J : Module.finrank F (Submodule.span F (G.col '' J)) = J.ncard :=
    finrank_span_image_eq_ncard hJ
  have hle : J.ncard ≤ I.ncard := by
    rw [← hfin_J, ← hfin_I]
    exact Submodule.finrank_mono hsub
  omega

/-- Representable column matroid of `G : Matrix (Fin k) (Fin n) F` constructed via
`IndepMatroid.ofFinite`. -/
def colMatroid {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) : Matroid (Fin n) :=
  (IndepMatroid.ofFinite
    (E := (Set.univ : Set (Fin n)))
    (hE := Set.finite_univ)
    (Indep := colIndep G)
    (indep_empty := linearIndepOn_empty F G.col)
    (indep_subset := fun _ _ hJ hIJ => hJ.mono hIJ)
    (indep_aug := colIndep_aug G)
    (subset_ground := fun _ _ => Set.subset_univ _)).matroid

@[simp]
theorem colMatroid_e_eq {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    (colMatroid G).E = Set.univ := rfl

@[simp]
theorem colMatroid_indep_iff {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (I : Set (Fin n)) :
    (colMatroid G).Indep I ↔ colIndep G I := Iff.rfl

/-- Every base of `colMatroid G` has cardinality `G.rank`. -/
theorem colMatroid_isBase_ncard_eq_rank {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) {B : Set (Fin n)} (hB : (colMatroid G).IsBase B) :
    B.ncard = G.rank := by
  have hmax : Maximal (colIndep G) B := hB
  have hspan_eq : Submodule.span F (G.col '' B) = Submodule.span F (Set.range G.col) := by
    refine le_antisymm (Submodule.span_mono (Set.image_subset_range _ _)) ?_
    refine Submodule.span_le.mpr ?_
    rintro v ⟨j, rfl⟩
    by_contra hnot
    have hins : colIndep G (insert j B) := hmax.prop.insert hnot
    have hjB : j ∉ B := fun hj => hnot (Submodule.subset_span ⟨j, hj, rfl⟩)
    exact hmax.not_prop_of_ssuperset (Set.ssubset_insert hjB) hins
  rw [Matrix.rank_eq_finrank_span_cols, ← hspan_eq, finrank_span_image_eq_ncard hmax.prop]

/-- The matroid rank `(colMatroid G).eRank` equals `G.rank`. -/
theorem colMatroid_eRank_eq_rank {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) :
    (colMatroid G).eRank = (G.rank : ℕ∞) := by
  obtain ⟨B, hB⟩ := (colMatroid G).exists_isBase
  have hB_fin : B.Finite := Set.toFinite B
  rw [← hB.encard_eq_eRank, ← hB_fin.cast_ncard_eq, colMatroid_isBase_ncard_eq_rank G hB]

private lemma square_det_ne_zero_iff_rank_eq {F : Type*} [Field F] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) F) :
    M.det ≠ 0 ↔ M.rank = k := by
  constructor
  · intro hdet
    simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  · intro hrank
    have hsurj : Function.Surjective M.mulVecLin :=
      Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa [Fintype.card_fin] using hrank)
    have hinj : Function.Injective M.mulVecLin := LinearMap.injective_iff_surjective.mpr hsurj
    intro hdet
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    apply hv_ne
    exact hinj (by simpa [Matrix.mulVecLin_apply] using hv_zero)

private lemma hasBasisMinor_univ_iff {F : Type*} [Field F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) (hk : (Finset.univ : Finset (Fin k)).card = k) :
    hasBasisMinor A Finset.univ hk ↔ A.det ≠ 0 := by
  let e := (Finset.univ : Finset (Fin k)).equivFinOfCardEq hk
  let eqv : Fin k ≃ Fin k :=
    { toFun := fun j => (e.symm j).1
      invFun := fun i => e ⟨i, Finset.mem_univ i⟩
      left_inv := fun j => by simp
      right_inv := fun i => by simp }
  have hrank : (basisMinorMatrix A Finset.univ hk).rank = A.rank := by
    change (A.submatrix (Equiv.refl (Fin k)) eqv).rank = A.rank
    exact Matrix.rank_submatrix A (Equiv.refl (Fin k)) eqv
  rw [hasBasisMinor, square_det_ne_zero_iff_rank_eq, hrank, ← square_det_ne_zero_iff_rank_eq]

/-- Exact correspondence between invertible `k × k` basis minors and `colMatroid` bases of
cardinality `k`. -/
theorem hasBasisMinor_iff_isBase {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (B : Finset (Fin n)) (hB : B.card = k) :
    hasBasisMinor G B hB ↔ (colMatroid G).IsBase (B : Set (Fin n)) := by
  let e : (B : Set (Fin n)) ≃ Fin k := B.equivFinOfCardEq hB
  have hcol_equiv :
      (colIndep G (B : Set (Fin n))) ↔
        LinearIndependent F (basisMinorMatrix G B hB).col := by
    rw [colIndep, LinearIndepOn, ← linearIndependent_equiv e.symm]
    rfl
  constructor
  · intro hMinor
    have hind : (colMatroid G).Indep (B : Set (Fin n)) := by
      rw [colMatroid_indep_iff, hcol_equiv]
      have hrank : (basisMinorMatrix G B hB).rank = k := by
        simpa [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hMinor
      rw [Matrix.rank_eq_finrank_span_cols] at hrank
      rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
      exact hrank.symm
    refine (colMatroid G).isBase_iff_maximal_indep.mpr ⟨hind, fun J hJ hBJ => ?_⟩
    have hJ_fin : J.Finite := Set.toFinite J
    have hsub : Submodule.span F (G.col '' J) ≤ Submodule.span F (Set.range G.col) :=
      Submodule.span_mono (Set.image_subset_range _ _)
    have hJ_card : J.ncard ≤ G.rank := by
      rw [Matrix.rank_eq_finrank_span_cols, ← finrank_span_image_eq_ncard hJ]
      exact Submodule.finrank_mono hsub
    have hGrank : G.rank = k := hasBasisMinor_rank_eq G B hB hMinor
    have hB_ncard : (B : Set (Fin n)).ncard = k := by
      rw [Set.ncard_coe_finset, hB]
    have hJ_le_B : J.ncard ≤ (B : Set (Fin n)).ncard := by omega
    exact (Set.eq_of_subset_of_ncard_le hBJ hJ_le_B hJ_fin).symm.subset
  · intro hBase
    have hli : LinearIndependent F (basisMinorMatrix G B hB).col :=
      hcol_equiv.mp hBase.indep
    have hrank : (basisMinorMatrix G B hB).rank = k := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have hcard := linearIndependent_iff_card_eq_finrank_span.mp hli
      rw [Fintype.card_fin] at hcard
      exact hcard.symm
    exact (square_det_ne_zero_iff_rank_eq (basisMinorMatrix G B hB)).mpr hrank

/-- Wait-free clean existence of an invertible `k × k` basis minor whenever `G.rank = k`. -/
theorem exists_basisMinor_of_rank_eq {F : Type*} [Field F] {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) F) (hG : G.rank = k) :
    ∃ (B : Finset (Fin n)) (hB : B.card = k), hasBasisMinor G B hB := by
  obtain ⟨Bset, hBase⟩ := (colMatroid G).exists_isBase
  have hBfin : Bset.Finite := Set.toFinite Bset
  let B : Finset (Fin n) := hBfin.toFinset
  have hB_coe : (B : Set (Fin n)) = Bset := Set.Finite.coe_toFinset hBfin
  have hBcard : B.card = k := by
    have h1 := colMatroid_isBase_ncard_eq_rank G hBase
    rw [← hB_coe, Set.ncard_coe_finset, hG] at h1
    exact h1
  refine ⟨B, hBcard, ?_⟩
  rw [hasBasisMinor_iff_isBase, hB_coe]
  exact hBase

/-! ## 3. Adelic Trace-Multiplier Transfer (`QuadraticSqrt2`) & `y^2 = x` Branched Sheets -/

/-- Exact element `re + im * √2 ∈ ℚ(√2)`. -/
@[ext]
structure QuadraticSqrt2 where
  re : ℚ
  im : ℚ
deriving DecidableEq

namespace QuadraticSqrt2

instance : Zero QuadraticSqrt2 := ⟨⟨0, 0⟩⟩
instance : One QuadraticSqrt2 := ⟨⟨1, 0⟩⟩
instance : Add QuadraticSqrt2 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg QuadraticSqrt2 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub QuadraticSqrt2 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul QuadraticSqrt2 :=
  ⟨fun x y => ⟨x.re * y.re + 2 * x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : QuadraticSqrt2).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadraticSqrt2).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadraticSqrt2).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadraticSqrt2).im = 0 := rfl
@[simp] lemma add_re (x y : QuadraticSqrt2) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : QuadraticSqrt2) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : QuadraticSqrt2) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : QuadraticSqrt2) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : QuadraticSqrt2) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : QuadraticSqrt2) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : QuadraticSqrt2) :
    (x * y).re = x.re * y.re + 2 * x.im * y.im := rfl
@[simp] lemma mul_im (x y : QuadraticSqrt2) :
    (x * y).im = x.re * y.im + x.im * y.re := rfl

instance : CommRing QuadraticSqrt2 where
  add_assoc x y z := by ext <;> simp <;> ring
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  mul_comm x y := by ext <;> simp <;> ring
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]

/-- Galois involution `re + im * √2 ↦ re - im * √2`. -/
def conj (x : QuadraticSqrt2) : QuadraticSqrt2 := ⟨x.re, -x.im⟩

/-- Field trace `Tr_{ℚ(√2)/ℚ}(re + im * √2) = 2 * re`. -/
def trace (x : QuadraticSqrt2) : ℚ := 2 * x.re

/-- Field norm `N_{ℚ(√2)/ℚ}(re + im * √2) = re^2 - 2 * im^2`. -/
def norm (x : QuadraticSqrt2) : ℚ := x.re ^ 2 - 2 * x.im ^ 2

/-- Front real embedding `re + im * √2 : QuadraticSqrt2 →+* ℝ`. -/
def embFront : QuadraticSqrt2 →+* ℝ where
  toFun x := (x.re : ℝ) + (x.im : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(x.im : ℝ) * (y.im : ℝ)) * hsq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, Rat.cast_add]
    ring

/-- Back real embedding `re - im * √2 : QuadraticSqrt2 →+* ℝ`. -/
def embBack : QuadraticSqrt2 →+* ℝ where
  toFun x := (x.re : ℝ) - (x.im : ℝ) * Real.sqrt 2
  map_one' := by simp
  map_mul' x y := by
    simp only [mul_re, mul_im, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    linear_combination (-(x.im : ℝ) * (y.im : ℝ)) * hsq
  map_zero' := by simp
  map_add' x y := by
    simp only [add_re, add_im, Rat.cast_add]
    ring

theorem embFront_add_embBack (x : QuadraticSqrt2) :
    embFront x + embBack x = (x.trace : ℝ) := by
  simp [embFront, embBack, trace]
  ring

theorem embFront_mul_embBack (x : QuadraticSqrt2) :
    embFront x * embBack x = (x.norm : ℝ) := by
  simp only [embFront, embBack, norm, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Rat.cast_sub, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [hsq]

/-- Trap T17 non-trivial witness for `QuadraticSqrt2`: fundamental Pell unit `3 - 2√2`. -/
def fundamentalUnit : QuadraticSqrt2 := ⟨3, -2⟩

theorem fundamentalUnit_norm : fundamentalUnit.norm = 1 := by
  norm_num [norm, fundamentalUnit]

theorem fundamentalUnit_trace : fundamentalUnit.trace = 6 := by
  norm_num [trace, fundamentalUnit]

example : embFront fundamentalUnit * embBack fundamentalUnit = 1 := by
  rw [embFront_mul_embBack, fundamentalUnit_norm]
  norm_num

/-- Adelic trace-multiplier transfer across front and back real embeddings of `ℚ(√2)`. -/
theorem adelic_trace_multiplier_transfer {ι : Type*}
    (lam : QuadraticSqrt2) (T : ι → QuadraticSqrt2) (i : ι) :
    ((lam * T i).trace : ℝ) = embFront lam * embFront (T i) + embBack lam * embBack (T i) := by
  rw [← embFront_add_embBack, map_mul, map_mul]

/-- Two-face isolation identity recovering the front-face target `Y` from the rational trace
`((lam * T).trace : ℝ)` up to back-face term `embBack lam * Z` and perturbation error. -/
theorem twoFace_isolation_identity (lam T : QuadraticSqrt2) (Y Z ε₁ δ₁ δ₂ : ℝ)
    (hlam : embFront lam = 1 + ε₁)
    (hFront : embFront T = Y + δ₁)
    (hBack : embBack T = Z + δ₂) :
    Y = ((lam * T).trace : ℝ) - embBack lam * Z -
      (ε₁ * Y + (1 + ε₁) * δ₁ + embBack lam * δ₂) := by
  rw [← embFront_add_embBack, map_mul, map_mul, hlam, hFront, hBack]
  ring

/-- Concrete multiplier `1/2 + (7/20)√2` isolating the front face (`≈ 1`) from the back face (`≈ 0`). -/
def twoFaceMultiplierSplit : QuadraticSqrt2 := ⟨1 / 2, 7 / 20⟩

theorem twoFace_multiplier_split_bounds :
    |embFront twoFaceMultiplierSplit - 1| < 1 / 100 ∧ |embBack twoFaceMultiplierSplit| < 1 / 100 := by
  have hlo : (1414 : ℝ) / 1000 < Real.sqrt 2 := by
    have : ((1414 : ℝ) / 1000) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hhi : Real.sqrt 2 < (1415 : ℝ) / 1000 := by
    have : 2 < ((1415 : ℝ) / 1000) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  simp only [embFront, embBack, twoFaceMultiplierSplit, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk]
  push_cast
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

end QuadraticSqrt2

/-- Normal-form polynomial `p₀(x) + y * p₁(x)` on the two-sheet branched cover `y^2 = x`. -/
structure BranchedSheetPoly where
  p0 : Polynomial ℝ
  p1 : Polynomial ℝ

/-- Trap T17 non-trivial witness for `BranchedSheetPoly`: `5 + 3x * y` (`≡ y^3 + 2xy + 5 mod y^2 - x`). -/
def sampleBranchedSheetPoly : BranchedSheetPoly :=
  { p0 := Polynomial.C 5, p1 := Polynomial.C 3 * Polynomial.X }

/-- Evaluation of a `BranchedSheetPoly` on `(x, y)`. -/
def evalBranchedSheet (p : BranchedSheetPoly) (x y : ℝ) : ℝ :=
  p.p0.eval x + y * p.p1.eval x

example : evalBranchedSheet sampleBranchedSheetPoly 4 2 = 29 := by
  simp [evalBranchedSheet, sampleBranchedSheetPoly]
  norm_num

/-- Both sheet branches `y = ±√x` solve `y^2 = x` for `x ≥ 0`. -/
theorem branchedSheet_root_sq (x : ℝ) (hx : 0 ≤ x) :
    (Real.sqrt x) ^ 2 = x ∧ (-Real.sqrt x) ^ 2 = x := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  exact ⟨hsq, by simpa [neg_sq] using hsq⟩

/-- Averaging the two sheets `y = ±√x` recovers `p₀(x)`. -/
theorem branchedSheet_trace_recovery (p : BranchedSheetPoly) (x : ℝ) :
    (evalBranchedSheet p x (Real.sqrt x) + evalBranchedSheet p x (-Real.sqrt x)) / 2 =
      p.p0.eval x := by
  unfold evalBranchedSheet
  ring

/-- Normalized sheet difference over `2√x` recovers `p₁(x)` for `x > 0`. -/
theorem branchedSheet_diff_recovery (p : BranchedSheetPoly) {x : ℝ} (hx : 0 < x) :
    (evalBranchedSheet p x (Real.sqrt x) - evalBranchedSheet p x (-Real.sqrt x)) /
        (2 * Real.sqrt x) =
      p.p1.eval x := by
  unfold evalBranchedSheet
  have hne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  field_simp [hne]
  ring

/-- At the branch locus `x = 0`, the two sheets coincide at `y = 0` and only `p₀(0)` survives. -/
theorem branchedSheet_branch_collapse (p : BranchedSheetPoly) :
    evalBranchedSheet p 0 0 = p.p0.eval 0 := by
  simp [evalBranchedSheet]

/-! ## 4. Explicit Joint ERHArithmeticTensor Bridges -/

/-- Joint projective-height, `ℚ(√2)` trace-transfer, and rational `padicNorm` product-formula
bridge combining `ProjectiveTensorHeightAndPrimeFamily` and `PrimeDivisibilityAndVandermonde`. -/
theorem sharedDiagonal_projective_height_and_padic_bridge
    {K ι α : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty ι] [Nonempty α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)]
    (b : ∀ i, Basis α K (M i)) {c : K} (hc : c ≠ 0)
    (lam T : QuadraticSqrt2) {q : ℚ} (hq : q ≠ 0) (S : Finset Nat.Primes)
    (hS : ∀ p : Nat.Primes, p ∉ S →
      padicValNat p.1 q.num.natAbs = 0 ∧ padicValNat p.1 q.den = 0) :
    projectiveLogHeight
        (c • fun p : ι → α => (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p) = 0 ∧
      ((lam * T).trace : ℝ) =
        QuadraticSqrt2.embFront lam * QuadraticSqrt2.embFront T +
          QuadraticSqrt2.embBack lam * QuadraticSqrt2.embBack T ∧
      |(q : ℝ)| * ∏ p ∈ S, (padicNorm p.1 q : ℝ) = 1 := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hnz : ∃ p : ι → α,
      (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p ≠ 0 := by
    refine ⟨fun _ => a₀, ?_⟩
    rw [sharedDiagonal_repr_const b a₀]
    exact one_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [projectiveLogHeight_smul_eq hc hnz, projectiveLogHeight_sharedDiagonal_eq_zero b]
  · exact QuadraticSqrt2.adelic_trace_multiplier_transfer lam (fun _ : Unit => T) ()
  · exact rational_product_formula_padicNorm hq S hS

/-- Joint weighted-prime linear-code, matroid, and segment-cost bridge combining
`ProjectiveTensorHeightAndPrimeFamily`, `EuclideanArithmeticTensorTriangle`, and
`MatrixCutPrice`. -/
theorem primePowerProd_code_matroid_rank_and_cost_bridge
    (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) {p : Nat.Primes}
    (hpS : p ∈ S) (hm : 0 < m p) (α : ℝ) (k : ℕ) :
    let Δ := primePowerProd S m
    let : Fact p.1.Prime := ⟨p.2⟩
    let D : ℝ := Real.log (Δ.natAbs : ℝ)
    (colMatroid (hiddenDependenceMatrix (Δ : ℚ))).eRank = 2 ∧
    (colMatroid (hiddenDependenceMatrix (Δ : ZMod p.1))).eRank = 1 ∧
    matrixPrice (1 : ℝ) (hiddenDependenceMatrix (Δ : ℚ)) = 1 ∧
    matrixPrice (1 : ℝ) (hiddenDependenceMatrix (Δ : ZMod p.1)) = 0 ∧
    hasBasisMinor (hiddenDependenceMatrix (Δ : ℚ)) (Finset.univ : Finset (Fin 2)) rfl ∧
    sharedInfoCost {0, 0 + D • unitDir α} (Finset.insert_nonempty 0 {0 + D • unitDir α}) (2 ^ k) =
      (k : ℝ) * ∑ q ∈ S, (m q : ℝ) * Real.log (q.1 : ℝ) := by
  intro Δ _ D
  have hrat_rank : (hiddenDependenceMatrix (Δ : ℚ)).rank = 2 :=
    hiddenDependenceMatrix_primePowerProd_rank_rat S m
  have hmod_rank : (hiddenDependenceMatrix (Δ : ZMod p.1)).rank = 1 :=
    hiddenDependenceMatrix_primePowerProd_rank_zmod_of_mem m hpS hm
  have hrat_det : (hiddenDependenceMatrix (Δ : ℚ)).det ≠ 0 := by
    rw [hiddenDependenceMatrix_det]
    exact_mod_cast primePowerProd_ne_zero S m
  have hminor : hasBasisMinor (hiddenDependenceMatrix (Δ : ℚ)) Finset.univ rfl :=
    (hasBasisMinor_univ_iff (hiddenDependenceMatrix (Δ : ℚ)) rfl).mpr hrat_det
  refine ⟨?_, ?_, ?_, ?_, hminor, ?_⟩
  · rw [colMatroid_eRank_eq_rank, hrat_rank]; rfl
  · rw [colMatroid_eRank_eq_rank, hmod_rank]; rfl
  · rw [matrixPrice_eq_rank, hrat_rank]; norm_num [Real.logb_self_eq_one]
  · rw [matrixPrice_eq_rank, hmod_rank]; simp
  · exact primePowerProd_sharedInfoCost_segment_eq S m α k

/-- Total residue-fiber collision multiplicity of `W : Fin n → ℤ` modulo a prime `p`. -/
def primeFiberMultiplicity {n : ℕ} (W : Fin n → ℤ) (p : Nat.Primes) : ℕ :=
  letI : NeZero p.1 := ⟨p.2.ne_zero⟩
  ∑ c : ZMod p.1, (fiber W p.1 c).card.choose 2

/-- Vandermonde residue-fiber multiplicity bound bridged through Stepanov's prime-logarithm
inequality (`PrimeDivisibilityAndVandermonde`). -/
theorem vandermonde_fiber_stepanov_log_bound
    {n : ℕ} (W : Fin n → ℤ)
    (hdet : FiniteVandermondeExclusionWitness.determinant W ≠ 0)
    (S : Finset Nat.Primes) :
    ∑ p ∈ S, (primeFiberMultiplicity W p : ℝ) * Real.log (p.1 : ℝ) ≤
      Real.log ((FiniteVandermondeExclusionWitness.determinant W).natAbs : ℝ) := by
  refine stepanov_prime_log_bound hdet S (primeFiberMultiplicity W) ?_
  intro p _
  have : NeZero p.1 := ⟨p.2.ne_zero⟩
  exact vandermonde_residue_fiber_multiplicity_dvd W p.1

/-- Joint adelic, two-error rank survival/drop, prime-power determinant, and 3-4-5 triangle
bridge combining all three `ERHArithmeticTensor` owner modules with `QuadraticSqrt2` and
`BranchedSheetPoly`. -/
theorem adelic_two_error_tri345_transfer_bridge
    (Z : Matrix (Fin 2) (Fin 2) ℤ)
    (h00 : Z 0 0 % 2 = 1) (h11 : Z 1 1 % 2 = 1)
    (h01 : Z 0 1 % 2 = 0) (h10 : Z 1 0 % 2 = 0)
    (p k : ℕ) (hk : 0 < k)
    (lam T : QuadraticSqrt2) (bp : BranchedSheetPoly) (x : ℝ) :
    let Zq : Matrix (Fin 2) (Fin 2) ℚ := Z.map Int.cast
    let Zdrop : Matrix (Fin 2) (Fin 2) ℚ := !![1, 16; (1 / 16 : ℚ), 1]
    (colMatroid Zq).eRank = 2 ∧
    hasBasisMinor Zq Finset.univ rfl ∧
    ¬ hasBasisMinor Zdrop Finset.univ rfl ∧
    ((hiddenDependenceMatrix ((p : ℤ) ^ k)).map (Int.cast : ℤ → ℚ)).det = (p : ℚ) ^ k ∧
    ((hiddenDependenceMatrix ((p : ℤ) ^ k)).map (Int.cast : ℤ → ZMod p)).det = 0 ∧
    ((lam * T).trace : ℝ) =
      QuadraticSqrt2.embFront lam * QuadraticSqrt2.embFront T +
        QuadraticSqrt2.embBack lam * QuadraticSqrt2.embBack T ∧
    (evalBranchedSheet bp x (Real.sqrt x) + evalBranchedSheet bp x (-Real.sqrt x)) / 2 =
      bp.p0.eval x ∧
    InfoGeometry.Geometry.PlanarMeanWidth.meanWidth {triA, triB, triC}
        (Finset.insert_nonempty triA {triB, triC}) =
      (QuadraticSqrt2.fundamentalUnit.trace : ℝ) ∧
    sharedInfoCost {triA, triB, triC} (Finset.insert_nonempty triA {triB, triC}) 2 = 6 := by
  intro Zq Zdrop
  have hsurv := two_error_rank_survival_int Z h00 h11 h01 h10
  have hZq_det : Zq.det ≠ 0 := by
    have hmap : Zq.det = (Z.det : ℚ) := by
      change ((Int.castRingHom ℚ).mapMatrix Z).det = Int.castRingHom ℚ Z.det
      exact (RingHom.map_det (Int.castRingHom ℚ) Z).symm
    rw [hmap]
    exact_mod_cast hsurv.2
  have hminor_Zq : hasBasisMinor Zq Finset.univ rfl :=
    (hasBasisMinor_univ_iff Zq rfl).mpr hZq_det
  have hdrop := two_error_rank_drop_witness
  have hnot_minor : ¬ hasBasisMinor Zdrop Finset.univ rfl := by
    rw [hasBasisMinor_univ_iff Zdrop rfl, not_not]
    exact hdrop.2
  have hpow := hiddenDependence_primePow_det_and_mod p k hk
  refine ⟨?_, hminor_Zq, hnot_minor, hpow.1, hpow.2, ?_, ?_, ?_, ?_⟩
  · rw [colMatroid_eRank_eq_rank, Matrix.rank_of_det_ne_zero hZq_det, Fintype.card_fin]; rfl
  · exact QuadraticSqrt2.adelic_trace_multiplier_transfer lam (fun _ : Unit => T) ()
  · exact branchedSheet_trace_recovery bp x
  · rw [tri345_meanWidth_eq_six, QuadraticSqrt2.fundamentalUnit_trace]
    norm_num
  · exact tri345_sharedInfoCost_two

/-- Explicit Trap T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) R` over any
nontrivial commutative ring `R`. -/
theorem codeMatroid_matrix2_noncomm_witness {R : Type*} [CommRing R] [Nontrivial R] :
    ∃ A B : Matrix (Fin 2) (Fin 2) R, A * B ≠ B * A :=
  mat2_noncomm_witness

end InfoGeometry.Arithmetic.ERHArithmeticTensor.CodeMatroidAdelicTransferBridge
