/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.ERHArithmeticTensor.SharedDiagonalAndMatrixRank
import InfoGeometry.Arithmetic.ERHArithmeticTensor.NumberFieldLogProductAndAsymptotics
import InfoGeometry.Geometry.PlanarMeanWidth

/-!
# Projective Adelic Tensor Height & Explicit Finite-Stage Weighted-Prime Family

Closes the finite-stage and structural debt separating the tensor/geometric layer from the
number-field/rank layer:

1. **Projective Weil / Arakelov Tensor Height (`projectiveLogHeight`)**:
   - Directly resolves the `localMonotone_smul_eq` scaling obstruction: whereas a naive norm cannot
     stay constant under nonzero scalar rescaling `T ↦ c • T`, the adelic projective logarithmic
     height sums `w.mult * log (sup_i w (T i))` over infinite places and `log (sup_i w (T i))`
     over finite places, which is strictly scaling-invariant (`projectiveLogHeight_smul_eq`) by
     `numberField_log_product_formula`.
   - Proves nonnegativity (`projectiveLogHeight_nonneg`) and exact vanishing on the product-basis
     coordinates of `sharedDiagonal` (`projectiveLogHeight_sharedDiagonal_eq_zero`).
2. **Explicit Weighted-Prime Matrix/Segment Family (`primePowerProd`)**:
   - Realizes `Δ(S, m) := ∏ p ∈ S, (p : ℤ) ^ (m p)` as the determinant of
     `hiddenDependenceMatrix (Δ(S, m))`.
   - Proves full rational rank `2` (`hiddenDependenceMatrix_primePowerProd_rank_rat`), rank drop to
     `1` modulo every prime `p ∈ S` with `0 < m p`, and exact finite-stage equality with planar
     shared-label information cost on a weighted-prime segment
     (`primePowerProd_sharedInfoCost_segment_eq`).
-/

noncomputable section

namespace InfoGeometry.Arithmetic.ERHArithmeticTensor

open scoped BigOperators
open PiTensorProduct Module
open InfoGeometry.Geometry.PlanarMeanWidth

/-! ## 1. Projective Weil / Arakelov Tensor Height -/

/-- `[kernel_verified]`: Local supremum norm of a finite coordinate vector `T : ι → K` at an
infinite place `w : NumberField.InfinitePlace K`. -/
def infPlaceSup {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (T : ι → K) (w : NumberField.InfinitePlace K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => w (T i))

/-- `[kernel_verified]`: Local supremum norm of a finite coordinate vector `T : ι → K` at a
finite place `w : NumberField.FinitePlace K`. -/
def finPlaceSup {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (T : ι → K) (w : NumberField.FinitePlace K) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => w (T i))

/-- `[kernel_verified]`: Projective Arakelov/Weil logarithmic height of a finite coordinate vector
`T : ι → K` over a number field `K`. -/
def projectiveLogHeight {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (T : ι → K) : ℝ :=
  (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup T w)) +
    ∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup T w)

lemma infPlaceSup_pos {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    {T : ι → K} (hT : ∃ i, T i ≠ 0) (w : NumberField.InfinitePlace K) :
    0 < infPlaceSup T w := by
  obtain ⟨i₀, hi₀⟩ := hT
  exact lt_of_lt_of_le (NumberField.InfinitePlace.pos_iff.mpr hi₀)
    (Finset.le_sup' (fun i => w (T i)) (Finset.mem_univ i₀))

lemma finPlaceSup_pos {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    {T : ι → K} (hT : ∃ i, T i ≠ 0) (w : NumberField.FinitePlace K) :
    0 < finPlaceSup T w := by
  obtain ⟨i₀, hi₀⟩ := hT
  exact lt_of_lt_of_le (NumberField.FinitePlace.pos_iff.mpr hi₀)
    (Finset.le_sup' (fun i => w (T i)) (Finset.mem_univ i₀))

lemma infPlaceSup_smul {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (c : K) (T : ι → K) (w : NumberField.InfinitePlace K) :
    infPlaceSup (c • T) w = w c * infPlaceSup T w := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    change w (c * T i) ≤ w c * infPlaceSup T w
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => w (T j)) (Finset.mem_univ i))
      (AbsoluteValue.nonneg w.1 c)
  · have ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => w (T i))
    have hle : w (c * T i₀) ≤ infPlaceSup (c • T) w :=
      Finset.le_sup' (fun i => w ((c • T) i)) (Finset.mem_univ i₀)
    rw [map_mul] at hle
    change w c * infPlaceSup T w ≤ infPlaceSup (c • T) w
    change infPlaceSup T w = w (T i₀) at hi₀
    rw [hi₀]
    exact hle

lemma finPlaceSup_smul {K ι : Type*} [Field K] [NumberField K] [Fintype ι] [Nonempty ι]
    (c : K) (T : ι → K) (w : NumberField.FinitePlace K) :
    finPlaceSup (c • T) w = w c * finPlaceSup T w := by
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le Finset.univ_nonempty _ fun i _ => ?_
    change w (c * T i) ≤ w c * finPlaceSup T w
    rw [map_mul]
    exact mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => w (T j)) (Finset.mem_univ i))
      (AbsoluteValue.nonneg w.1 c)
  · have ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => w (T i))
    have hle : w (c * T i₀) ≤ finPlaceSup (c • T) w :=
      Finset.le_sup' (fun i => w ((c • T) i)) (Finset.mem_univ i₀)
    rw [map_mul] at hle
    change w c * finPlaceSup T w ≤ finPlaceSup (c • T) w
    change finPlaceSup T w = w (T i₀) at hi₀
    rw [hi₀]
    exact hle

lemma log_finPlaceSup_finite_support {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [Nonempty ι] {T : ι → K} (hT : ∃ i, T i ≠ 0) :
    (Function.support (fun w : NumberField.FinitePlace K => Real.log (finPlaceSup T w))).Finite := by
  obtain ⟨i₀, hi₀⟩ := hT
  have hfin_union :
      (Set.iUnion (fun i : {i : ι // T i ≠ 0} =>
        Function.mulSupport (fun w : NumberField.FinitePlace K => w (T i.1)))).Finite := by
    refine Set.finite_iUnion fun i => NumberField.FinitePlace.hasFiniteMulSupport i.2
  refine hfin_union.subset ?_
  intro w hw
  rw [Function.mem_support] at hw
  have hne1 : finPlaceSup T w ≠ 1 := fun h1 => hw (by rw [h1, Real.log_one])
  have ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => w (T i))
  change finPlaceSup T w = w (T j) at hj
  have hjpos : 0 < w (T j) := by
    have hi₀_pos : 0 < w (T i₀) := NumberField.FinitePlace.pos_iff.mpr hi₀
    have hle : w (T i₀) ≤ finPlaceSup T w :=
      Finset.le_sup' (fun i => w (T i)) (Finset.mem_univ i₀)
    linarith
  have hjne : T j ≠ 0 := (NumberField.FinitePlace.pos_iff).mp hjpos
  refine Set.mem_iUnion.mpr ⟨⟨j, hjne⟩, ?_⟩
  rw [Function.mem_mulSupport]
  intro h1
  apply hne1
  change w (T j) = 1 at h1
  exact hj.trans h1

/-- `[kernel_verified]`: Projective height scaling invariance over an arbitrary number field `K`:
`projectiveLogHeight (c • T) = projectiveLogHeight T` for every nonzero `c : K` whenever `T` has a
nonzero coordinate (resolving the `localMonotone_smul_eq` rescaling obstruction). -/
theorem projectiveLogHeight_smul_eq {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [Nonempty ι] {c : K} (hc : c ≠ 0) {T : ι → K} (hT : ∃ i, T i ≠ 0) :
    projectiveLogHeight (c • T) = projectiveLogHeight T := by
  have hc_sup : ∃ i, (c • T) i ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hT
    exact ⟨i₀, mul_ne_zero hc hi₀⟩
  have hS1 := log_finPlaceSup_finite_support hT
  have hS2 := log_finPlaceSup_finite_support hc_sup
  have hSc := NumberField.FinitePlace.hasFiniteMulSupport hc
  let S : Set (NumberField.FinitePlace K) :=
    (Function.support (fun w => Real.log (finPlaceSup T w))) ∪
      (Function.support (fun w => Real.log (finPlaceSup (c • T) w))) ∪
      (Function.mulSupport (fun w : NumberField.FinitePlace K => w c))
  have hS_fin : S.Finite := (hS1.union hS2).union hSc
  let F : Finset (NumberField.FinitePlace K) := hS_fin.toFinset
  have hfin_c : (∑ᶠ w : NumberField.FinitePlace K, Real.log (w c)) = ∑ w ∈ F, Real.log (w c) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    refine Set.mem_union_right _ ?_
    rw [Function.mem_mulSupport]
    intro h1
    apply hw
    show Real.log (w c) = 0
    rw [h1, Real.log_one]
  have hfin_T :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup T w)) =
        ∑ w ∈ F, Real.log (finPlaceSup T w) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Set.mem_union_left _ (Set.mem_union_left _ hw)
  have hfin_cT :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup (c • T) w)) =
        ∑ w ∈ F, Real.log (finPlaceSup (c • T) w) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Set.mem_union_left _ (Set.mem_union_right _ hw)
  have hinf_split :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup (c • T) w)) =
        (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w c)) +
          ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup T w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [infPlaceSup_smul,
      Real.log_mul (NumberField.InfinitePlace.pos_iff.mpr hc).ne' (infPlaceSup_pos hT w).ne',
      mul_add]
  have hfin_split :
      ∑ w ∈ F, Real.log (finPlaceSup (c • T) w) =
        ∑ w ∈ F, Real.log (w c) + ∑ w ∈ F, Real.log (finPlaceSup T w) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [finPlaceSup_smul,
      Real.log_mul (NumberField.FinitePlace.pos_iff.mpr hc).ne' (finPlaceSup_pos hT w).ne']
  unfold projectiveLogHeight
  rw [hinf_split, hfin_cT, hfin_split, ← hfin_c, ← hfin_T]
  have hpf := numberField_log_product_formula hc
  linarith

/-- `[kernel_verified]`: Nonnegativity of `projectiveLogHeight T` whenever `T` has a nonzero
coordinate. -/
theorem projectiveLogHeight_nonneg {K ι : Type*} [Field K] [NumberField K]
    [Fintype ι] [Nonempty ι] {T : ι → K} (hT : ∃ i, T i ≠ 0) :
    0 ≤ projectiveLogHeight T := by
  have ⟨i₀, hi₀⟩ := hT
  have hS1 := log_finPlaceSup_finite_support hT
  have hS0 : (Function.support fun w : NumberField.FinitePlace K => Real.log (w (T i₀))).Finite := by
    refine (NumberField.FinitePlace.hasFiniteMulSupport hi₀).subset fun w hw => ?_
    rw [Function.mem_support] at hw
    rw [Function.mem_mulSupport]
    intro h1
    exact hw (by show Real.log (w (T i₀)) = 0; rw [h1, Real.log_one])
  let F : Finset (NumberField.FinitePlace K) := (hS1.union hS0).toFinset
  have hfin_T :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup T w)) =
        ∑ w ∈ F, Real.log (finPlaceSup T w) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Set.mem_union_left _ hw
  have hfin_0 :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (w (T i₀))) =
        ∑ w ∈ F, Real.log (w (T i₀)) := by
    refine finsum_eq_sum_of_support_subset _ fun w hw => ?_
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact Set.mem_union_right _ hw
  have hinf_le :
      ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (w (T i₀)) ≤
        ∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup T w) := by
    refine Finset.sum_le_sum fun w _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact Real.log_le_log (NumberField.InfinitePlace.pos_iff.mpr hi₀)
      (Finset.le_sup' (fun i => w (T i)) (Finset.mem_univ i₀))
  have hfin_le :
      ∑ w ∈ F, Real.log (w (T i₀)) ≤ ∑ w ∈ F, Real.log (finPlaceSup T w) := by
    refine Finset.sum_le_sum fun w _ => ?_
    exact Real.log_le_log (NumberField.FinitePlace.pos_iff.mpr hi₀)
      (Finset.le_sup' (fun i => w (T i)) (Finset.mem_univ i₀))
  have hpf := numberField_log_product_formula hi₀
  unfold projectiveLogHeight
  rw [hfin_T]
  rw [hfin_0] at hpf
  linarith

/-- `[kernel_verified]`: Product-basis coordinate representation of `sharedDiagonal` has
exact projective logarithmic height `0` over any number field `K`. -/
theorem projectiveLogHeight_sharedDiagonal_eq_zero
    {K ι α : Type*} [Field K] [NumberField K]
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Nonempty ι] [Nonempty α]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module K (M i)]
    (b : ∀ i, Basis α K (M i)) :
    projectiveLogHeight
      (fun p : ι → α => (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p) = 0 := by
  let coords : (ι → α) → K :=
    fun p => (Basis.piTensorProduct b).repr (sharedDiagonal (fun i => b i)) p
  have hcoord_val : ∀ p : ι → α, coords p = 0 ∨ coords p = 1 := by
    intro p
    by_cases hp : ∃ i j : ι, p i ≠ p j
    · exact Or.inl (sharedDiagonal_repr_ne_const b hp)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      have hconst : p = fun _ => p i₀ := by
        funext j
        by_contra hne
        exact hp ⟨j, i₀, hne⟩
      rw [hconst]
      exact Or.inr (sharedDiagonal_repr_const b (p i₀))
  obtain ⟨a₀⟩ := ‹Nonempty α›
  have hconst1 : coords (fun _ => a₀) = 1 := sharedDiagonal_repr_const b a₀
  have hinf1 : ∀ w : NumberField.InfinitePlace K, infPlaceSup coords w = 1 := by
    intro w
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
      rcases hcoord_val p with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hle : w (coords (fun _ => a₀)) ≤ infPlaceSup coords w :=
        Finset.le_sup' (fun p => w (coords p)) (Finset.mem_univ (fun _ => a₀))
      simpa [hconst1] using hle
  have hfin1 : ∀ w : NumberField.FinitePlace K, finPlaceSup coords w = 1 := by
    intro w
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le Finset.univ_nonempty _ fun p _ => ?_
      rcases hcoord_val p with h0 | h1
      · simp [h0]
      · simp [h1]
    · have hle : w (coords (fun _ => a₀)) ≤ finPlaceSup coords w :=
        Finset.le_sup' (fun p => w (coords p)) (Finset.mem_univ (fun _ => a₀))
      simpa [hconst1] using hle
  have hinf_sum :
      (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup coords w)) = 0 :=
    Finset.sum_eq_zero fun w _ => by rw [hinf1 w, Real.log_one, mul_zero]
  have hfin_sum :
      (∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup coords w)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun w => by rw [hfin1 w, Real.log_one]
  show (∑ w : NumberField.InfinitePlace K, (w.mult : ℝ) * Real.log (infPlaceSup coords w)) +
      ∑ᶠ w : NumberField.FinitePlace K, Real.log (finPlaceSup coords w) = 0
  rw [hinf_sum, hfin_sum, add_zero]

/-! ## 2. Explicit Finite-Stage Weighted-Prime Matrix & Segment Family -/

/-- `[kernel_verified]`: Weighted prime-power product `∏ p ∈ S, p ^ m p`. -/
def primePowerProd (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) : ℤ :=
  ∏ p ∈ S, (p.1 : ℤ) ^ m p

lemma primePowerProd_pos (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) :
    0 < primePowerProd S m := by
  refine Finset.prod_pos fun p _ => pow_pos ?_ (m p)
  exact_mod_cast p.2.pos

lemma primePowerProd_ne_zero (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) :
    primePowerProd S m ≠ 0 :=
  (primePowerProd_pos S m).ne'

/-- `[kernel_verified]`: Exact logarithmic decomposition of `|primePowerProd S m|` as the
weighted prime-logarithm sum `∑ p ∈ S, m p * log p`. -/
theorem primePowerProd_log_eq_sum (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) :
    Real.log ((primePowerProd S m).natAbs : ℝ) = ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) := by
  have hpos := primePowerProd_pos S m
  have hnat : ((primePowerProd S m).natAbs : ℝ) = (primePowerProd S m : ℝ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg hpos.le]
  rw [hnat]
  unfold primePowerProd
  push_cast
  rw [Real.log_prod (fun p _ => pow_ne_zero _ (Nat.cast_ne_zero.mpr p.2.ne_zero))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Real.log_pow]

/-- `[kernel_verified]`: Over `ℚ`, the hidden-dependence matrix evaluated at `primePowerProd S m`
always has full rank `2`. -/
theorem hiddenDependenceMatrix_primePowerProd_rank_rat
    (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) :
    (hiddenDependenceMatrix ((primePowerProd S m : ℤ) : ℚ)).rank = 2 := by
  refine hiddenDependenceMatrix_rank_ne_zero ?_
  exact_mod_cast primePowerProd_ne_zero S m

/-- `[kernel_verified]`: Modulo any prime `p ∈ S` with nonzero multiplicity `0 < m p`, the rank
of `hiddenDependenceMatrix (primePowerProd S m)` drops to `1`. -/
theorem hiddenDependenceMatrix_primePowerProd_rank_zmod_of_mem
    {S : Finset Nat.Primes} (m : Nat.Primes → ℕ) {p : Nat.Primes}
    (hpS : p ∈ S) (hm : 0 < m p) :
    let : Fact p.1.Prime := ⟨p.2⟩
    (hiddenDependenceMatrix (primePowerProd S m : ZMod p.1)).rank = 1 := by
  let : Fact p.1.Prime := ⟨p.2⟩
  refine hiddenDependenceMatrix_zmod_rank_of_dvd ?_
  have hdvd1 : (p.1 : ℤ) ∣ (p.1 : ℤ) ^ m p := dvd_pow_self (p.1 : ℤ) hm.ne'
  exact dvd_trans hdvd1 (Finset.dvd_prod_of_mem (fun q => (q.1 : ℤ) ^ m q) hpS)

/-- `[kernel_verified]`: Finite-stage equivalence between weighted-prime log height and the
planar shared-label information cost of the calibrated segment `{0, (log Δ) • unitDir α}` with
`2^k` labels. -/
theorem primePowerProd_sharedInfoCost_segment_eq
    (S : Finset Nat.Primes) (m : Nat.Primes → ℕ) (α : ℝ) (k : ℕ) :
    let D : ℝ := Real.log ((primePowerProd S m).natAbs : ℝ)
    sharedInfoCost {0, 0 + D • unitDir α} (Finset.insert_nonempty 0 {0 + D • unitDir α}) (2 ^ k) =
      (k : ℝ) * ∑ p ∈ S, (m p : ℝ) * Real.log (p.1 : ℝ) := by
  intro D
  have hD_nonneg : 0 ≤ D := by
    have h1 : (1 : ℝ) ≤ ((primePowerProd S m).natAbs : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Int.natAbs_pos.mpr (primePowerProd_ne_zero S m))
    exact Real.log_nonneg h1
  rw [sharedInfoCost_two_pow, meanWidth_pair_eq_abs_length 0 D α, abs_of_nonneg hD_nonneg]
  dsimp only [D]
  rw [primePowerProd_log_eq_sum]

end InfoGeometry.Arithmetic.ERHArithmeticTensor
