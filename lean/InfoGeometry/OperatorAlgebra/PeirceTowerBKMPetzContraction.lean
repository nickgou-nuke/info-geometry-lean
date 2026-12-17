/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
import InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
import InfoGeometry.Canonical.SouriauOnsagerBKMStrictPositivity
import InfoGeometry.Canonical.KuboMoriBogoliubovMetric
import InfoGeometry.Analysis.BKMResolventIntegral
import InfoGeometry.Algebra.IwasawaRealKAN
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

/-!
# Peirce-Tower BKM Petz Contraction, Resolvent-Pole Scaling & Weyl-Gauge Positive-Cone Factorization

This bridge unifies four complementary structures using existing `.olean`-built owners:

1. **Part (a) — Peirce-Pinching BKM Pythagorean Split & Petz Monotonicity**:
   - On general noncommutative `SouriauOnsagerBKM.FaithfulDensityOperator n`, any `*`-projection
     `PeircePartition` commuting with `D.rho` commutes with all `CFC.rpow D.rho s`, making
     `P.pinch` self-adjoint under `D.bkmRealBilinForm h_rpow`, yielding exact Pythagorean
     orthogonality, Petz contraction, saturation `↔ X = P.pinch X`, and monotonicity along any
     `Refines P Q` tower.
   - On spectral `bkmTangentMetric ρ`, block partitions `block : n → ι` satisfy the exact
     analogous Pythagorean split, Petz contraction, saturation criterion, and tower monotonicity,
     with `(ρ.bkmWeight i j)⁻¹ = logDividedDifference (ρ.eigenvalues i) (ρ.eigenvalues j)`.
2. **Part (b) — Pure-State Resolvent-Pole Regularization Scaling**:
   - Reusing `InfoGeometry.Analysis.logDividedDifference`, proves exact `ε⁻¹` diagonal-pole
     and logarithmic `log(1/ε)` cross-block blow-up as `ε → 0⁺`, alongside interior continuity.
3. **Part (c) — Unnormalized Positive-Cone Weyl-Gauge Scaling & Global `AN` Factorization**:
   - Establishes generator-shift Weyl covariance `exp(H + φI) = e^φ exp(H)`, Weyl weight `+1`
     of `uncenteredBkmRealBilinForm`, strict Weyl weight `0` of the affine-invariant metric on
     `Ring.inverse`, horizontal projection orthogonality/Pythagorean split recovering the
     normalized BKM metric, and `K`-frame-independent `Nᴴ A² N` factorization bridged from
     `IwasawaRealKAN.IwasawaKAN2`.
-/

open Filter MeasureTheory Set Matrix
open scoped _root_.Topology ComplexOrder NNReal

namespace InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction

open SouriauOnsagerBKM
open InfoGeometry.OperatorAlgebra.RecursivePeirceTower
open InfoGeometry.OperatorAlgebra.GNSRepresentationAndPetzMonotoneMetrics
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.CblinfunMatrix
open InfoGeometry.Analysis
open InfoGeometry.Algebra.IwasawaRealKAN
open KuboMoriBogoliubov

/-! ### Part (a) — Carrier 1: Noncommutative `FaithfulDensityOperator n` -/

section NoncommPeirceBKM

variable {n : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A `*`-compatible Peirce pinching intertwines the operator adjoint. -/
theorem star_pinch (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i) (X : FiniteOperatorAlgebra n) :
    star (P.pinch X) = P.pinch (star X) := by
  unfold PeircePartition.pinch
  rw [ContinuousLinearMap.star_eq_adjoint,
    map_sum (ContinuousLinearMap.adjoint : FiniteOperatorAlgebra n ≃ₗᵢ⋆[ℂ] FiniteOperatorAlgebra n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ContinuousLinearMap.star_eq_adjoint]
  simp only [StarMul.star_mul, hP_star, mul_assoc]

/-- Any projection commuting with `D.rho` commutes with all real CFC powers `D.rpow s`. -/
theorem commute_rpow_proj (D : FaithfulDensityOperator n)
    (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_comm : ∀ i, Commute D.rho (P.proj i)) (s : ℝ) (i : ι) :
    Commute (D.rpow s) (P.proj i) := by
  unfold FaithfulDensityOperator.rpow
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real D.strictlyPositive.nonneg]
  exact (hP_comm i).cfc_real (fun x : ℝ => x ^ s)

/-- Pointwise self-adjointness of Peirce pinching inside the Kubo–Mori integrand. -/
theorem kuboMoriIntegrand_pinch_left_eq_right (D : FaithfulDensityOperator n)
    (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X Y : FiniteOperatorAlgebra n) (s : ℝ) :
    D.kuboMoriIntegrand (P.pinch X) Y s = D.kuboMoriIntegrand X (P.pinch Y) s := by
  unfold FaithfulDensityOperator.kuboMoriIntegrand
  rw [star_pinch P hP_star X]
  unfold PeircePartition.pinch
  simp only [Finset.mul_sum, Finset.sum_mul]
  change (finiteOperatorTraceLinear n)
      (∑ i : ι, D.rpow s * (P.proj i * star X * P.proj i) * D.rpow (1 - s) * Y) =
    (finiteOperatorTraceLinear n)
      (∑ i : ι, D.rpow s * star X * D.rpow (1 - s) * (P.proj i * Y * P.proj i))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 : D.rpow s * P.proj i = P.proj i * D.rpow s :=
    (commute_rpow_proj D P hP_comm s i).eq
  have hc2 : P.proj i * D.rpow (1 - s) = D.rpow (1 - s) * P.proj i :=
    (commute_rpow_proj D P hP_comm (1 - s) i).symm.eq
  have hL : D.rpow s * (P.proj i * star X * P.proj i) * D.rpow (1 - s) * Y =
      P.proj i * (D.rpow s * star X * D.rpow (1 - s) * P.proj i * Y) := by
    calc
      D.rpow s * (P.proj i * star X * P.proj i) * D.rpow (1 - s) * Y
          = ((D.rpow s * P.proj i) * star X * (P.proj i * D.rpow (1 - s))) * Y := by
              noncomm_ring
      _ = ((P.proj i * D.rpow s) * star X * (D.rpow (1 - s) * P.proj i)) * Y := by
              rw [hc1, hc2]
      _ = P.proj i * (D.rpow s * star X * D.rpow (1 - s) * P.proj i * Y) := by
              noncomm_ring
  have hR : (D.rpow s * star X * D.rpow (1 - s) * P.proj i * Y) * P.proj i =
      D.rpow s * star X * D.rpow (1 - s) * (P.proj i * Y * P.proj i) := by
    noncomm_ring
  simp only [finiteOperatorTraceLinear_apply]
  rw [hL, finiteOperatorTrace_mul_comm, hR]

/-- **Self-adjointness of Peirce pinching** under the real BKM bilinear form. -/
theorem bkmRealBilinForm_pinch_left_eq_right (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow) (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X Y : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow (P.pinch X) Y = D.bkmRealBilinForm h_rpow X (P.pinch Y) := by
  simp only [FaithfulDensityOperator.bkmRealBilinForm_apply]
  have hpair : D.kuboMoriPairing (P.pinch X) Y = D.kuboMoriPairing X (P.pinch Y) := by
    unfold FaithfulDensityOperator.kuboMoriPairing
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact kuboMoriIntegrand_pinch_left_eq_right D P hP_star hP_comm X Y s
  exact congrArg Complex.re hpair

/-- **Pythagorean orthogonality** between the pinched sector and off-diagonal coherence sector. -/
theorem bkmRealBilinForm_pinch_orthog (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow) (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow (P.pinch X) (X - P.pinch X) = 0 := by
  rw [map_sub, ← bkmRealBilinForm_pinch_left_eq_right D h_rpow P hP_star hP_comm (P.pinch X) X,
    P.pinch_idem, sub_self]

/-- **Noncommutative BKM Pythagorean Split** across a commuting `*`-Peirce partition. -/
theorem bkmRealBilinForm_pythagorean_split (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow) (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow X X =
      D.bkmRealBilinForm h_rpow (P.pinch X) (P.pinch X) +
        D.bkmRealBilinForm h_rpow (X - P.pinch X) (X - P.pinch X) := by
  have hdecomp : X = P.pinch X + (X - P.pinch X) := (add_sub_cancel (P.pinch X) X).symm
  have horth : D.bkmRealBilinForm h_rpow (P.pinch X) (X - P.pinch X) = 0 :=
    bkmRealBilinForm_pinch_orthog D h_rpow P hP_star hP_comm X
  have horth' : D.bkmRealBilinForm h_rpow (X - P.pinch X) (P.pinch X) = 0 := by
    rw [(D.bkmRealBilinForm_symm h_rpow).eq, horth]
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, horth, horth']
  ring

/-- **Petz Contraction under Peirce Pinching** for `FaithfulDensityOperator n`. -/
theorem bkmRealBilinForm_pinch_le (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow) (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow (P.pinch X) (P.pinch X) ≤ D.bkmRealBilinForm h_rpow X X := by
  rw [bkmRealBilinForm_pythagorean_split D h_rpow P hP_star hP_comm X]
  have hnonneg : 0 ≤ D.bkmRealBilinForm h_rpow (X - P.pinch X) (X - P.pinch X) := by
    simpa only [FaithfulDensityOperator.bkmRealBilinForm_apply] using
      D.kuboMoriPairing_self_re_nonneg (X - P.pinch X) h_rpow
  linarith

/-- **Saturation Criterion**: Petz pinching preserves the BKM norm iff `X` commutes with `P`. -/
theorem bkmRealBilinForm_pinch_eq_iff (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow) (P : PeircePartition (FiniteOperatorAlgebra n) ι)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (X : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow (P.pinch X) (P.pinch X) = D.bkmRealBilinForm h_rpow X X ↔
      X = P.pinch X := by
  rw [bkmRealBilinForm_pythagorean_split D h_rpow P hP_star hP_comm X]
  have hzero : D.bkmRealBilinForm h_rpow (X - P.pinch X) (X - P.pinch X) = 0 ↔
      X - P.pinch X = 0 := by
    simpa only [FaithfulDensityOperator.bkmRealBilinForm_apply] using
      D.kuboMoriPairing_self_re_eq_zero_iff (X - P.pinch X) h_rpow
  constructor
  · intro heq
    have hrem : D.bkmRealBilinForm h_rpow (X - P.pinch X) (X - P.pinch X) = 0 := by linarith
    exact sub_eq_zero.mp (hzero.mp hrem)
  · intro hx
    have hrem : D.bkmRealBilinForm h_rpow (X - P.pinch X) (X - P.pinch X) = 0 :=
      hzero.mpr (sub_eq_zero.mpr hx)
    linarith

/-- **Bratteli / Peirce Tower Petz Monotonicity**: along `Refines P Q`, finer pinching
(`Q.pinch`, projecting onto the smaller commutant `{Q_j}' ⊆ {P_i}'`) contracts further. -/
theorem bkmRealBilinForm_refines_tower_le (D : FaithfulDensityOperator n)
    (h_rpow : Continuous D.rpow)
    {P : PeircePartition (FiniteOperatorAlgebra n) ι}
    {Q : PeircePartition (FiniteOperatorAlgebra n) κ}
    (hR : PeircePartition.Refines P Q)
    (hP_star : ∀ i, star (P.proj i) = P.proj i)
    (hP_comm : ∀ i, Commute D.rho (P.proj i))
    (hQ_star : ∀ j, star (Q.proj j) = Q.proj j)
    (hQ_comm : ∀ j, Commute D.rho (Q.proj j))
    (X : FiniteOperatorAlgebra n) :
    D.bkmRealBilinForm h_rpow (Q.pinch X) (Q.pinch X) ≤
        D.bkmRealBilinForm h_rpow (P.pinch X) (P.pinch X) ∧
      D.bkmRealBilinForm h_rpow (P.pinch X) (P.pinch X) ≤
        D.bkmRealBilinForm h_rpow X X := by
  refine ⟨?_, bkmRealBilinForm_pinch_le D h_rpow P hP_star hP_comm X⟩
  rw [← PeircePartition.pinch_comp_of_refines_left hR X]
  exact bkmRealBilinForm_pinch_le D h_rpow Q hQ_star hQ_comm (P.pinch X)

end NoncommPeirceBKM

/-! ### Part (a) — Carrier 2: Spectral `bkmTangentMetric` -/

section SpectralPeirceBKM

variable {n ι κ : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- Exact link between `FaithfulDensityState.bkmWeight` and `logDividedDifference`. -/
theorem inv_bkmWeight_eq_logDividedDifference (ρ : FaithfulDensityState n) (i j : n) :
    (ρ.bkmWeight i j)⁻¹ =
      logDividedDifference (ρ.eigenvalues i) (ρ.eigenvalues j) := by
  unfold FaithfulDensityState.bkmWeight logDividedDifference
  split_ifs with hij
  · rfl
  · exact inv_div _ _

/-- Peirce partition on `Matrix n n ℂ` induced by an index block map `block : n → ι`. -/
def blockPeircePartition (block : n → ι) : PeircePartition (Matrix n n ℂ) ι where
  proj a := Matrix.diagonal (fun i : n => if block i = a then (1 : ℂ) else 0)
  idem a := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
      by_cases ha : block i = a <;> simp [ha]
    · simp [hij]
  orthog {a b} hab := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.zero_apply]
      by_cases ha : block i = a
      · simp [ha, hab]
      · simp [ha]
    · simp [hij]
  complete := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

@[simp]
theorem blockPeircePartition_star (block : n → ι) (a : ι) :
    star ((blockPeircePartition block).proj a) = (blockPeircePartition block).proj a := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [blockPeircePartition, Matrix.star_apply, Matrix.diagonal_apply_eq]
    split_ifs <;> simp
  · simp [blockPeircePartition, Matrix.star_apply, Matrix.diagonal_apply_ne, hij, Ne.symm hij]

theorem blockPeircePartition_comm_diagDensityMatrix (ρ : FaithfulDensityState n)
    (block : n → ι) (a : ι) :
    Commute (diagDensityMatrix ρ) ((blockPeircePartition block).proj a) := by
  rw [Commute, SemiconjBy]
  ext i j
  simp only [diagDensityMatrix, blockPeircePartition, Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j <;> simp [hij, mul_comm]

theorem blockPeircePartition_pinch_apply (block : n → ι) (X : Matrix n n ℂ) (i j : n) :
    ((blockPeircePartition block).pinch X) i j = if block i = block j then X i j else 0 := by
  unfold PeircePartition.pinch blockPeircePartition
  simp only [Matrix.sum_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [Finset.sum_eq_single (block i)]
  · by_cases hij : block i = block j
    · simp [hij]
    · have hji : block j ≠ block i := Ne.symm hij
      simp [hij, hji]
  · intro a _ hai
    simp [hai.symm]
  · intro hmem
    exact (hmem (Finset.mem_univ (block i))).elim

theorem blockPeircePartition_sub_pinch_apply (block : n → ι) (X : Matrix n n ℂ) (i j : n) :
    (X - (blockPeircePartition block).pinch X) i j =
      if block i = block j then 0 else X i j := by
  rw [Matrix.sub_apply, blockPeircePartition_pinch_apply]
  split_ifs <;> simp

/-- A coarse-graining map `block_coarse = f ∘ block_fine` induces a `Refines` witness. -/
def blockPeircePartition_refines {block_coarse : n → ι} {block_fine : n → κ}
    (f : κ → ι) (hfac : ∀ i, block_coarse i = f (block_fine i)) :
    PeircePartition.Refines (blockPeircePartition block_coarse) (blockPeircePartition block_fine) where
  parent := f
  absorb_left a := by
    ext i j
    simp only [blockPeircePartition, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hfine : block_fine i = a
      · have hcoarse : block_coarse i = f a := (hfac i).trans (congrArg f hfine)
        simp [hfine, hcoarse]
      · simp [hfine]
    · simp [hij]
  absorb_right a := by
    ext i j
    simp only [blockPeircePartition, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq]
      by_cases hfine : block_fine i = a
      · have hcoarse : block_coarse i = f a := (hfac i).trans (congrArg f hfine)
        simp [hfine, hcoarse]
      · simp [hfine]
    · simp [hij]

private lemma bkmTangentMetric_nonneg (ρ : FaithfulDensityState n) (X : Matrix n n ℂ) :
    0 ≤ bkmTangentMetric ρ X := by
  unfold bkmTangentMetric
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact div_nonneg (Complex.normSq_nonneg _) (le_of_lt (ρ.bkm_weight_pos i j))

private lemma bkmTangentMetric_eq_zero_iff (ρ : FaithfulDensityState n) (X : Matrix n n ℂ) :
    bkmTangentMetric ρ X = 0 ↔ X = 0 := by
  constructor
  · intro hzero
    unfold bkmTangentMetric at hzero
    have houter : ∀ i ∈ Finset.univ,
        ∑ j : n, Complex.normSq (X i j) / ρ.bkmWeight i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        div_nonneg (Complex.normSq_nonneg _) (le_of_lt (ρ.bkm_weight_pos i j))).mp hzero
    ext i j
    have hinner : Complex.normSq (X i j) / ρ.bkmWeight i j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        div_nonneg (Complex.normSq_nonneg _) (le_of_lt (ρ.bkm_weight_pos i j'))).mp
        (houter i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hnorm : Complex.normSq (X i j) = 0 :=
      (div_eq_zero_iff.mp hinner).resolve_right (ρ.bkm_weight_pos i j).ne'
    exact Complex.normSq_eq_zero.mp hnorm
  · rintro rfl
    simp [bkmTangentMetric]

/-- **Spectral BKM Pythagorean Split** under block Peirce pinching. -/
theorem bkmTangentMetric_pythagorean_split (ρ : FaithfulDensityState n)
    (block : n → ι) (X : Matrix n n ℂ) :
    let P := blockPeircePartition block
    bkmTangentMetric ρ X =
      bkmTangentMetric ρ (P.pinch X) + bkmTangentMetric ρ (X - P.pinch X) := by
  intro P
  unfold bkmTangentMetric
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := blockPeircePartition_pinch_apply block X i j
  have h2 := blockPeircePartition_sub_pinch_apply block X i j
  change Complex.normSq (X i j) / ρ.bkmWeight i j =
    Complex.normSq ((blockPeircePartition block).pinch X i j) / ρ.bkmWeight i j +
      Complex.normSq ((X - (blockPeircePartition block).pinch X) i j) / ρ.bkmWeight i j
  rw [h1, h2]
  by_cases h : block i = block j <;> simp [h]

/-- **Spectral Petz Contraction** under block Peirce pinching. -/
theorem bkmTangentMetric_pinch_le (ρ : FaithfulDensityState n)
    (block : n → ι) (X : Matrix n n ℂ) :
    let P := blockPeircePartition block
    bkmTangentMetric ρ (P.pinch X) ≤ bkmTangentMetric ρ X := by
  intro P
  have hsplit := bkmTangentMetric_pythagorean_split ρ block X
  dsimp only at hsplit
  have hnonneg : 0 ≤ bkmTangentMetric ρ (X - P.pinch X) := bkmTangentMetric_nonneg ρ _
  rw [hsplit]
  exact le_add_of_nonneg_right hnonneg

/-- **Spectral Saturation Criterion**: equality holds iff `X` is block-diagonal (`X = P.pinch X`). -/
theorem bkmTangentMetric_pinch_eq_iff (ρ : FaithfulDensityState n)
    (block : n → ι) (X : Matrix n n ℂ) :
    let P := blockPeircePartition block
    bkmTangentMetric ρ (P.pinch X) = bkmTangentMetric ρ X ↔ X = P.pinch X := by
  intro P
  have hsplit := bkmTangentMetric_pythagorean_split ρ block X
  dsimp only at hsplit
  have hzero := bkmTangentMetric_eq_zero_iff ρ (X - P.pinch X)
  constructor
  · intro heq
    have hrem : bkmTangentMetric ρ (X - P.pinch X) = 0 :=
      add_left_cancel (a := bkmTangentMetric ρ (P.pinch X)) (by rw [← hsplit, heq, add_zero])
    exact sub_eq_zero.mp (hzero.mp hrem)
  · intro hx
    have hrem : bkmTangentMetric ρ (X - P.pinch X) = 0 := hzero.mpr (sub_eq_zero.mpr hx)
    rw [hsplit, hrem, add_zero]

/-- **Spectral Bratteli / Peirce Tower Petz Monotonicity** along `block_coarse = f ∘ block_fine`. -/
theorem bkmTangentMetric_refines_tower_le (ρ : FaithfulDensityState n)
    {block_coarse : n → ι} {block_fine : n → κ}
    (f : κ → ι) (hfac : ∀ i, block_coarse i = f (block_fine i)) (X : Matrix n n ℂ) :
    let P := blockPeircePartition block_coarse
    let Q := blockPeircePartition block_fine
    bkmTangentMetric ρ (Q.pinch X) ≤ bkmTangentMetric ρ (P.pinch X) ∧
      bkmTangentMetric ρ (P.pinch X) ≤ bkmTangentMetric ρ X := by
  intro P Q
  refine ⟨?_, bkmTangentMetric_pinch_le ρ block_coarse X⟩
  have hR : PeircePartition.Refines P Q := blockPeircePartition_refines f hfac
  rw [← PeircePartition.pinch_comp_of_refines_left hR X]
  exact bkmTangentMetric_pinch_le ρ block_fine (P.pinch X)

end SpectralPeirceBKM

/-! ### Part (b) — Pure-State Resolvent-Pole Regularization Scaling -/

section PureStateResolventScaling

/-- Convex-mixture regularized eigenvalue for `ρ_ε = (1 - ε) ρ + ε I / d`. -/
def regEigenvalue (d : ℕ) (p ε : ℝ) : ℝ :=
  (1 - ε) * p + ε / (d : ℝ)

/-- Exact `ε⁻¹` pole on the additive-shift zero-eigenvalue diagonal. -/
theorem logDividedDifference_shift_zero (ε : ℝ) :
    logDividedDifference (0 + ε) (0 + ε) = ε⁻¹ := by
  simp [logDividedDifference_self]

/-- Exact `(d / ε)` pole on the convex-mixture zero-eigenvalue diagonal. -/
theorem logDividedDifference_reg_zero {d : ℕ} (ε : ℝ) :
    logDividedDifference (regEigenvalue d 0 ε) (regEigenvalue d 0 ε) = (d : ℝ) * ε⁻¹ := by
  rw [logDividedDifference_self, regEigenvalue, mul_zero, zero_add, inv_div]
  ring

/-- Additive-shift diagonal zero-eigenvalue weight diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logDividedDifference_shift_zero_atTop :
    Tendsto (fun ε : ℝ => logDividedDifference (0 + ε) (0 + ε)) (𝓝[>] 0) atTop := by
  simpa [logDividedDifference_shift_zero] using tendsto_inv_nhdsGT_zero

/-- Convex-mixture diagonal zero-eigenvalue weight diverges to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logDividedDifference_reg_zero_atTop {d : ℕ} (hd : 0 < d) :
    Tendsto (fun ε : ℝ => logDividedDifference (regEigenvalue d 0 ε) (regEigenvalue d 0 ε))
      (𝓝[>] 0) atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hlim : Tendsto (fun ε : ℝ => (d : ℝ) * ε⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop hd_pos tendsto_inv_nhdsGT_zero
  have heq : (fun ε : ℝ => logDividedDifference (regEigenvalue d 0 ε) (regEigenvalue d 0 ε)) =
      fun ε : ℝ => (d : ℝ) * ε⁻¹ :=
    funext (logDividedDifference_reg_zero (d := d))
  rw [heq]
  exact hlim

/-- Exact additive-shift cross-block logarithmic divided difference `(0 < p, q = 0)`. -/
theorem logDividedDifference_shift_cross {p : ℝ} (hp : 0 < p) (ε : ℝ) :
    logDividedDifference (p + ε) (0 + ε) = (Real.log (p + ε) - Real.log ε) / p := by
  have hne : p + ε ≠ ε := fun h => hp.ne' (by linarith)
  simp only [logDividedDifference, zero_add, ite_eq_right hne]
  rw [show p + ε - ε = p by ring]

/-- Exact convex-mixture cross-block logarithmic divided difference `(0 < p, q = 0)`. -/
theorem logDividedDifference_reg_cross {d : ℕ} {p ε : ℝ}
    (hp : 0 < p) (hε : ε < 1) :
    logDividedDifference (regEigenvalue d p ε) (regEigenvalue d 0 ε) =
      (Real.log ((1 - ε) * p + ε / d) - Real.log (ε / d)) / ((1 - ε) * p) := by
  have hpos : 0 < (1 - ε) * p := mul_pos (sub_pos.mpr hε) hp
  have hne : regEigenvalue d p ε ≠ regEigenvalue d 0 ε := by
    intro heq
    have hdiff : regEigenvalue d p ε - regEigenvalue d 0 ε = (1 - ε) * p := by
      simp [regEigenvalue]
    rw [heq, sub_self] at hdiff
    exact hpos.ne hdiff
  simp only [logDividedDifference, ite_eq_right hne]
  have h0 : regEigenvalue d 0 ε = ε / (d : ℝ) := by simp [regEigenvalue]
  have hsub : regEigenvalue d p ε - regEigenvalue d 0 ε = (1 - ε) * p := by
    simp [regEigenvalue]
  rw [hsub, h0, regEigenvalue]

/-- Additive-shift cross-block weight diverges logarithmically to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logDividedDifference_shift_cross_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun ε : ℝ => logDividedDifference (p + ε) (0 + ε)) (𝓝[>] 0) atTop := by
  have heq : (fun ε : ℝ => logDividedDifference (p + ε) (0 + ε)) =
      (fun ε : ℝ => (Real.log (p + ε) - Real.log ε) / p) := by
    funext ε
    exact logDividedDifference_shift_cross hp ε
  rw [heq]
  have h1 : Tendsto (fun ε : ℝ => Real.log (p + ε)) (𝓝[>] 0) (𝓝 (Real.log p)) := by
    have hadd : Tendsto (fun ε : ℝ => p + ε) (𝓝[>] 0) (𝓝 (p + 0)) :=
      (continuousAt_id.const_add p).continuousWithinAt
    rw [add_zero] at hadd
    exact (Real.continuousAt_log hp.ne').tendsto.comp hadd
  have h2 : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hnum : Tendsto (fun ε : ℝ => Real.log (p + ε) - Real.log ε) (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using h1.add_atTop h2
  exact hnum.atTop_div_const hp

/-- Convex-mixture cross-block weight diverges logarithmically to `+∞` as `ε → 0⁺`. -/
theorem tendsto_logDividedDifference_reg_cross_atTop {d : ℕ} {p : ℝ}
    (hp : 0 < p) (hd : 0 < d) :
    Tendsto (fun ε : ℝ => logDividedDifference (regEigenvalue d p ε) (regEigenvalue d 0 ε))
      (𝓝[>] 0) atTop := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hcongr :
      (fun ε : ℝ =>
          (Real.log ((1 - ε) * p + ε / d) - Real.log (ε / d)) / ((1 - ε) * p)) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => logDividedDifference (regEigenvalue d p ε) (regEigenvalue d 0 ε)) := by
    filter_upwards [hev_lt] with ε hε
    exact (logDividedDifference_reg_cross hp hε).symm
  refine Tendsto.congr' hcongr ?_
  have hlin : Tendsto (fun ε : ℝ => (1 - ε) * p + ε / d) (𝓝[>] 0) (𝓝 p) := by
    have hcont : Continuous (fun ε : ℝ => (1 - ε) * p + ε / (d : ℝ)) := by fun_prop
    have hlim := hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa using hlim
  have hlog1 : Tendsto (fun ε : ℝ => Real.log ((1 - ε) * p + ε / d)) (𝓝[>] 0) (𝓝 (Real.log p)) :=
    (Real.continuousAt_log hp.ne').tendsto.comp hlin
  have hdivd : Tendsto (fun ε : ℝ => ε / (d : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun ε : ℝ => ε / (d : ℝ)) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
      simpa using hlim
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε hd_pos
  have hlog2 : Tendsto (fun ε : ℝ => -Real.log (ε / d)) (𝓝[>] 0) atTop :=
    tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hdivd)
  have hnum : Tendsto (fun ε : ℝ => Real.log ((1 - ε) * p + ε / d) - Real.log (ε / d))
      (𝓝[>] 0) atTop := by
    simpa only [sub_eq_add_neg] using hlog1.add_atTop hlog2
  have hden_inv : Tendsto (fun ε : ℝ => ((1 - ε) * p)⁻¹) (𝓝[>] 0) (𝓝 p⁻¹) := by
    have hden : Tendsto (fun ε : ℝ => (1 - ε) * p) (𝓝[>] 0) (𝓝 p) := by
      have hcont : Continuous (fun ε : ℝ => (1 - ε) * p) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
      simpa using hlim
    exact hden.inv₀ hp.ne'
  have hprod : Tendsto
      (fun ε : ℝ => (Real.log ((1 - ε) * p + ε / d) - Real.log (ε / d)) * ((1 - ε) * p)⁻¹)
      (𝓝[>] 0) atTop :=
    hnum.atTop_mul_pos (inv_pos.mpr hp) hden_inv
  simpa only [div_eq_mul_inv] using hprod

/-- Interior regularity: for strictly positive eigenvalues `0 < p, q`, the regularized
logarithmic divided difference converges to `logDividedDifference p q` as `ε → 0⁺`. -/
theorem tendsto_logDividedDifference_reg_interior {d : ℕ} {p q : ℝ}
    (hp : 0 < p) (hq : 0 < q) :
    Tendsto (fun ε : ℝ => logDividedDifference (regEigenvalue d p ε) (regEigenvalue d q ε))
      (𝓝[>] 0) (𝓝 (logDividedDifference p q)) := by
  have hreg_tendsto (r : ℝ) : Tendsto (fun ε : ℝ => regEigenvalue d r ε) (𝓝[>] 0) (𝓝 r) := by
    have hcont : Continuous (fun ε : ℝ => regEigenvalue d r ε) := by
      unfold regEigenvalue
      fun_prop
    have hlim := hcont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi (0 : ℝ)))
    simpa [regEigenvalue] using hlim
  by_cases hpq : p = q
  · subst hpq
    simp only [logDividedDifference_self]
    exact (hreg_tendsto p).inv₀ hp.ne'
  · have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
    have hcongr :
        (fun ε : ℝ =>
            (Real.log (regEigenvalue d p ε) - Real.log (regEigenvalue d q ε)) /
              (regEigenvalue d p ε - regEigenvalue d q ε)) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => logDividedDifference (regEigenvalue d p ε) (regEigenvalue d q ε)) := by
      filter_upwards [hev_lt] with ε hε
      have hne : regEigenvalue d p ε ≠ regEigenvalue d q ε := by
        intro heq
        have hdiff : regEigenvalue d p ε - regEigenvalue d q ε = (1 - ε) * (p - q) := by
          unfold regEigenvalue
          ring
        rw [heq, sub_self] at hdiff
        have h1e : (1 - ε) ≠ 0 := (sub_pos.mpr hε).ne'
        have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
        exact mul_ne_zero h1e hpq' hdiff.symm
      simp [logDividedDifference, hne]
    refine Tendsto.congr' hcongr ?_
    have hlogp : Tendsto (fun ε : ℝ => Real.log (regEigenvalue d p ε)) (𝓝[>] 0) (𝓝 (Real.log p)) :=
      (Real.continuousAt_log hp.ne').tendsto.comp (hreg_tendsto p)
    have hlogq : Tendsto (fun ε : ℝ => Real.log (regEigenvalue d q ε)) (𝓝[>] 0) (𝓝 (Real.log q)) :=
      (Real.continuousAt_log hq.ne').tendsto.comp (hreg_tendsto q)
    have hdiff : Tendsto (fun ε : ℝ => regEigenvalue d p ε - regEigenvalue d q ε)
        (𝓝[>] 0) (𝓝 (p - q)) :=
      (hreg_tendsto p).sub (hreg_tendsto q)
    have hlim : Tendsto
        (fun ε : ℝ =>
          (Real.log (regEigenvalue d p ε) - Real.log (regEigenvalue d q ε)) /
            (regEigenvalue d p ε - regEigenvalue d q ε))
        (𝓝[>] 0) (𝓝 ((Real.log p - Real.log q) / (p - q))) :=
      (hlogp.sub hlogq).div hdiff (sub_ne_zero.mpr hpq)
    simpa [logDividedDifference, hpq] using hlim

end PureStateResolventScaling

/-! ### Part (c) — Unnormalized Positive-Cone Weyl-Gauge Scaling & Global `AN` Factorization -/

section PositiveConeWeylAndKAN

variable {n : ℕ}

/-- Unnormalized positive-cone operator: strictly positive without `trace_one` normalization. -/
structure UnnormalizedDensityOperator (n : ℕ) where
  rho : FiniteOperatorAlgebra n
  strictlyPositive : IsStrictlyPositive rho

namespace UnnormalizedDensityOperator

/-- Real powers of an unnormalized positive-cone operator via `CFC.rpow`. -/
def rpow (D : UnnormalizedDensityOperator n) (s : ℝ) : FiniteOperatorAlgebra n :=
  CFC.rpow D.rho s

@[simp] theorem rpow_zero (D : UnnormalizedDensityOperator n) : D.rpow 0 = 1 :=
  CFC.rpow_zero D.rho D.strictlyPositive.nonneg

@[simp] theorem rpow_one (D : UnnormalizedDensityOperator n) : D.rpow 1 = D.rho :=
  CFC.rpow_one D.rho D.strictlyPositive.nonneg

theorem rpow_add (D : UnnormalizedDensityOperator n) (s t : ℝ) :
    D.rpow (s + t) = D.rpow s * D.rpow t :=
  CFC.rpow_add D.strictlyPositive.isUnit

@[simp] theorem star_rpow (D : UnnormalizedDensityOperator n) (s : ℝ) :
    star (D.rpow s) = D.rpow s :=
  (CFC.rpow_nonneg (a := D.rho) (y := s)).isSelfAdjoint.star_eq

theorem rpow_half_mul_self (D : UnnormalizedDensityOperator n) (s : ℝ) :
    D.rpow (s / 2) * D.rpow (s / 2) = D.rpow s := by
  rw [← D.rpow_add]
  congr 1
  ring

theorem rpow_one_sub_half_mul_self (D : UnnormalizedDensityOperator n) (s : ℝ) :
    D.rpow ((1 - s) / 2) * D.rpow ((1 - s) / 2) = D.rpow (1 - s) := by
  rw [← D.rpow_add]
  congr 1
  ring

/-- Sesquilinear uncentered Kubo–Mori integrand `Tr(ρ̃^s A* ρ̃^(1-s) B)`. -/
def kuboMoriIntegrand (D : UnnormalizedDensityOperator n)
    (A B : FiniteOperatorAlgebra n) (s : ℝ) : ℂ :=
  finiteOperatorTrace (D.rpow s * star A * D.rpow (1 - s) * B)

/-- Uncentered Kubo–Mori pairing `∫₀¹ Tr(ρ̃^s A* ρ̃^(1-s) B) ds`. -/
def kuboMoriPairing (D : UnnormalizedDensityOperator n)
    (A B : FiniteOperatorAlgebra n) : ℂ :=
  ∫ s in (0 : ℝ)..1, D.kuboMoriIntegrand A B s

theorem continuous_kuboMoriIntegrand_of_continuous_rpow
    (D : UnnormalizedDensityOperator n) (A B : FiniteOperatorAlgebra n)
    (h_rpow : Continuous D.rpow) :
    Continuous (D.kuboMoriIntegrand A B) := by
  unfold kuboMoriIntegrand
  change Continuous (fun s =>
    finiteOperatorTraceCLM n (D.rpow s * star A * D.rpow (1 - s) * B))
  fun_prop

theorem kuboMoriIntegrand_conj_symm (D : UnnormalizedDensityOperator n)
    (A B : FiniteOperatorAlgebra n) (s : ℝ) :
    star (D.kuboMoriIntegrand A B s) = D.kuboMoriIntegrand B A s := by
  unfold kuboMoriIntegrand
  rw [← finiteOperatorTrace_star]
  simp only [StarMul.star_mul, star_star, D.star_rpow]
  calc
    finiteOperatorTrace (star B * (D.rpow (1 - s) * (A * D.rpow s))) =
      finiteOperatorTrace ((star B * D.rpow (1 - s) * A) * D.rpow s) := by
        simp only [mul_assoc]
    _ = finiteOperatorTrace (D.rpow s * (star B * D.rpow (1 - s) * A)) :=
        finiteOperatorTrace_mul_comm _ _
    _ = finiteOperatorTrace (D.rpow s * star B * D.rpow (1 - s) * A) := by
        simp only [mul_assoc]

theorem kuboMoriPairing_conj_symm_of_continuous_rpow
    (D : UnnormalizedDensityOperator n) (A B : FiniteOperatorAlgebra n)
    (h_rpow : Continuous D.rpow) :
    star (D.kuboMoriPairing A B) = D.kuboMoriPairing B A := by
  have h_int : IntervalIntegrable (D.kuboMoriIntegrand A B) MeasureTheory.volume 0 1 :=
    (D.continuous_kuboMoriIntegrand_of_continuous_rpow A B h_rpow).intervalIntegrable 0 1
  unfold kuboMoriPairing
  calc
    star (∫ s in (0 : ℝ)..1, D.kuboMoriIntegrand A B s)
        = ∫ s in (0 : ℝ)..1, star (D.kuboMoriIntegrand A B s) := by
          symm
          exact ContinuousLinearMap.intervalIntegral_comp_comm
            Complex.conjCLE.toContinuousLinearMap h_int
    _ = ∫ s in (0 : ℝ)..1, D.kuboMoriIntegrand B A s := by
          refine intervalIntegral.integral_congr fun s _ => ?_
          exact D.kuboMoriIntegrand_conj_symm A B s

theorem kuboMoriPairing_add_right (D : UnnormalizedDensityOperator n)
    (A B C : FiniteOperatorAlgebra n) (h_rpow : Continuous D.rpow) :
    D.kuboMoriPairing A (B + C) = D.kuboMoriPairing A B + D.kuboMoriPairing A C := by
  unfold kuboMoriPairing
  have hB : IntervalIntegrable (D.kuboMoriIntegrand A B) MeasureTheory.volume 0 1 :=
    (D.continuous_kuboMoriIntegrand_of_continuous_rpow A B h_rpow).intervalIntegrable 0 1
  have hC : IntervalIntegrable (D.kuboMoriIntegrand A C) MeasureTheory.volume 0 1 :=
    (D.continuous_kuboMoriIntegrand_of_continuous_rpow A C h_rpow).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add hB hC]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold kuboMoriIntegrand
  simp only [mul_add]
  exact (finiteOperatorTraceLinear n).map_add _ _

theorem kuboMoriPairing_real_smul_right (D : UnnormalizedDensityOperator n)
    (r : ℝ) (A B : FiniteOperatorAlgebra n) :
    D.kuboMoriPairing A (r • B) = r • D.kuboMoriPairing A B := by
  unfold kuboMoriPairing
  change (∫ s in (0 : ℝ)..1, D.kuboMoriIntegrand A ((r : ℂ) • B) s) =
    (r : ℂ) • (∫ s in (0 : ℝ)..1, D.kuboMoriIntegrand A B s)
  rw [← intervalIntegral.integral_smul (r : ℂ)]
  refine intervalIntegral.integral_congr fun s _ => ?_
  unfold kuboMoriIntegrand
  rw [mul_smul_comm]
  exact (finiteOperatorTraceLinear n).map_smul (r : ℂ) _

theorem kuboMoriPairing_add_left (D : UnnormalizedDensityOperator n)
    (A C B : FiniteOperatorAlgebra n) (h_rpow : Continuous D.rpow) :
    D.kuboMoriPairing (A + C) B = D.kuboMoriPairing A B + D.kuboMoriPairing C B := by
  rw [← D.kuboMoriPairing_conj_symm_of_continuous_rpow B (A + C) h_rpow,
    D.kuboMoriPairing_add_right B A C h_rpow, star_add,
    D.kuboMoriPairing_conj_symm_of_continuous_rpow B A h_rpow,
    D.kuboMoriPairing_conj_symm_of_continuous_rpow B C h_rpow]

theorem kuboMoriPairing_real_smul_left (D : UnnormalizedDensityOperator n)
    (r : ℝ) (A B : FiniteOperatorAlgebra n) (h_rpow : Continuous D.rpow) :
    D.kuboMoriPairing (r • A) B = r • D.kuboMoriPairing A B := by
  rw [← D.kuboMoriPairing_conj_symm_of_continuous_rpow B (r • A) h_rpow,
    D.kuboMoriPairing_real_smul_right r B A]
  change star ((r : ℂ) • D.kuboMoriPairing B A) = _
  rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    D.kuboMoriPairing_conj_symm_of_continuous_rpow B A h_rpow]
  rfl

/-- Uncentered real BKM bilinear form on `FiniteOperatorAlgebra n` for an unnormalized
positive-cone operator `D : UnnormalizedDensityOperator n`. -/
def uncenteredBkmRealBilinForm (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) :
    LinearMap.BilinForm ℝ (FiniteOperatorAlgebra n) :=
  LinearMap.mk₂ ℝ (fun A B => (D.kuboMoriPairing A B).re)
    (fun A C B => by rw [D.kuboMoriPairing_add_left A C B h_rpow, Complex.add_re])
    (fun r A B => by rw [D.kuboMoriPairing_real_smul_left r A B h_rpow]; simp)
    (fun A B C => by rw [D.kuboMoriPairing_add_right A B C h_rpow, Complex.add_re])
    (fun r A B => by rw [D.kuboMoriPairing_real_smul_right r A B]; simp)

@[simp] theorem uncenteredBkmRealBilinForm_apply (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) (A B : FiniteOperatorAlgebra n) :
    D.uncenteredBkmRealBilinForm h_rpow A B = (D.kuboMoriPairing A B).re :=
  rfl

theorem uncenteredBkmRealBilinForm_symm (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) :
    (D.uncenteredBkmRealBilinForm h_rpow).IsSymm := by
  refine ⟨fun A B => ?_⟩
  have hs := D.kuboMoriPairing_conj_symm_of_continuous_rpow A B h_rpow
  simpa [uncenteredBkmRealBilinForm] using congrArg Complex.re hs

end UnnormalizedDensityOperator

/-- Weyl-gauge scaling `ρ̃ ↦ e^φ ρ̃` on the positive cone. -/
def weylScale (D : UnnormalizedDensityOperator n) (φ : ℝ) :
    UnnormalizedDensityOperator n where
  rho := Real.exp φ • D.rho
  strictlyPositive := IsStrictlyPositive.smul (Real.exp_pos φ) D.strictlyPositive

/-- **Generator-shift Weyl covariance (`H ↦ H + φ I`)** in any complex Banach algebra. -/
theorem exp_add_real_smul_one {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (H : A) (φ : ℝ) :
    NormedSpace.exp (H + (φ : ℂ) • (1 : A)) = (Real.exp φ : ℂ) • NormedSpace.exp H := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hcomm : Commute H ((φ : ℂ) • (1 : A)) := (Commute.one_right H).smul_right (φ : ℂ)
  have hscalar : NormedSpace.exp ((φ : ℂ) • (1 : A)) = (Real.exp φ : ℂ) • (1 : A) := by
    rw [← Algebra.algebraMap_eq_smul_one (R := ℂ) (A := A),
      ← NormedSpace.algebraMap_exp_comm (𝔸 := A) (φ : ℂ),
      ← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_exp,
      Algebra.algebraMap_eq_smul_one (R := ℂ) (A := A)]
  rw [NormedSpace.exp_add_of_commute hcomm, hscalar, mul_smul_comm, mul_one]

/-- Positive scalar scaling law for `CFC.rpow` on strictly positive operators. -/
theorem rpow_smul_pos (a : FiniteOperatorAlgebra n) (ha : IsStrictlyPositive a)
    {c : ℝ} (hc : 0 < c) (s : ℝ) :
    CFC.rpow (c • a) s = (c ^ s) • CFC.rpow a s := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc'_pos : 0 < c' := hc
  have hsmul : c • a = cfc (fun x : ℝ≥0 => c' * x) a := by
    rw [cfc_const_mul_id c' a ha.nonneg]
    rfl
  have hcont : ContinuousOn (fun x : ℝ≥0 => x ^ s) ((fun x : ℝ≥0 => c' * x) '' spectrum ℝ≥0 a) := by
    refine NNReal.continuousOn_rpow_const (.inl ?_)
    rintro ⟨x, hx, hcx⟩
    have hx0 : x = 0 := by
      rcases mul_eq_zero.mp hcx with hc0 | hx0
      · exact (hc'_pos.ne' hc0).elim
      · exact hx0
    exact spectrum.zero_notMem ℝ≥0 ha.isUnit (hx0 ▸ hx)
  calc
    CFC.rpow (c • a) s = cfc (fun x : ℝ≥0 => x ^ s) (cfc (fun x : ℝ≥0 => c' * x) a) := by
        rw [CFC.rpow, hsmul]
    _ = cfc (fun x : ℝ≥0 => (c' * x) ^ s) a := by
        rw [← cfc_comp (fun x : ℝ≥0 => x ^ s) (fun x : ℝ≥0 => c' * x) a ha.nonneg hcont]
        rfl
    _ = cfc (fun x : ℝ≥0 => (c' ^ s) * (x ^ s)) a := by
        refine cfc_congr fun x _ => ?_
        exact NNReal.mul_rpow
    _ = (c' ^ s) • cfc (fun x : ℝ≥0 => x ^ s) a := by
        have hcont2 : ContinuousOn (fun x : ℝ≥0 => x ^ s) (spectrum ℝ≥0 a) :=
          NNReal.continuousOn_rpow_const (.inl (spectrum.zero_notMem ℝ≥0 ha.isUnit))
        exact cfc_const_mul (c' ^ s) (fun x : ℝ≥0 => x ^ s) a hcont2
    _ = (c ^ s) • CFC.rpow a s := rfl

theorem weylScale_rpow (D : UnnormalizedDensityOperator n) (φ s : ℝ) :
    (weylScale D φ).rpow s = Real.exp (s * φ) • D.rpow s := by
  unfold UnnormalizedDensityOperator.rpow weylScale
  rw [rpow_smul_pos D.rho D.strictlyPositive (Real.exp_pos φ) s,
    ← Real.exp_mul, mul_comm φ s]

theorem continuous_rpow_weylScale (D : UnnormalizedDensityOperator n) (φ : ℝ)
    (h_rpow : Continuous D.rpow) :
    Continuous (weylScale D φ).rpow := by
  have hfun : (weylScale D φ).rpow = fun s : ℝ => Real.exp (s * φ) • D.rpow s := by
    funext s
    exact weylScale_rpow D φ s
  rw [hfun]
  exact (Real.continuous_exp.comp (continuous_id.mul continuous_const)).smul h_rpow

/-- **Exact Weyl Weight `+1`** of the uncentered BKM bilinear form under `ρ̃ ↦ e^φ ρ̃`. -/
theorem uncenteredBkmRealBilinForm_weylScale (D : UnnormalizedDensityOperator n)
    (φ : ℝ) (h_rpow : Continuous D.rpow)
    (h_rpow_scaled : Continuous (weylScale D φ).rpow)
    (X Y : FiniteOperatorAlgebra n) :
    (weylScale D φ).uncenteredBkmRealBilinForm h_rpow_scaled X Y =
      Real.exp φ * D.uncenteredBkmRealBilinForm h_rpow X Y := by
  simp only [UnnormalizedDensityOperator.uncenteredBkmRealBilinForm_apply]
  have hpair : (weylScale D φ).kuboMoriPairing X Y = (Real.exp φ : ℂ) • D.kuboMoriPairing X Y := by
    unfold UnnormalizedDensityOperator.kuboMoriPairing
    rw [← intervalIntegral.integral_smul (Real.exp φ : ℂ)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold UnnormalizedDensityOperator.kuboMoriIntegrand
    rw [weylScale_rpow D φ s, weylScale_rpow D φ (1 - s)]
    have hmul :
        (Real.exp (s * φ) • D.rpow s) * star X * (Real.exp ((1 - s) * φ) • D.rpow (1 - s)) * Y =
          (Real.exp φ : ℂ) • (D.rpow s * star X * D.rpow (1 - s) * Y) := by
      change ((Real.exp (s * φ) : ℂ) • D.rpow s) * star X *
          ((Real.exp ((1 - s) * φ) : ℂ) • D.rpow (1 - s)) * Y =
        (Real.exp φ : ℂ) • (D.rpow s * star X * D.rpow (1 - s) * Y)
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      congr 2
      ring
    rw [hmul]
    exact (finiteOperatorTraceLinear n).map_smul (Real.exp φ : ℂ) _
  rw [hpair]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Scaling of `Ring.inverse` on units by a nonzero real scalar. -/
theorem ringInverse_smul_unit {A : Type*} [Ring A] [Algebra ℝ A]
    (u : Aˣ) {c : ℝ} (hc : c ≠ 0) :
    Ring.inverse (c • (u : A)) = c⁻¹ • Ring.inverse (u : A) := by
  let v : Aˣ :=
    { val := c • (u : A)
      inv := c⁻¹ • (↑u⁻¹ : A)
      val_inv := by
        rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Units.mul_inv]
      inv_val := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul, Units.inv_mul] }
  change Ring.inverse (v : A) = c⁻¹ • Ring.inverse (u : A)
  rw [Ring.inverse_unit v, Ring.inverse_unit u]
  rfl

/-- **Exact Weyl Weight `0` of the Affine-Invariant Metric** `τ(ρ̃⁻¹ V₁ ρ̃⁻¹ V₂)` directly on
`Ring.inverse` / `Units` without duplicating `NoncommBanachLogFrechetHessian`. -/
theorem affineInvariantMetric_weylInvariant {A R : Type*}
    [Ring A] [Algebra ℝ A] [AddCommMonoid R] [Module ℝ R]
    (τ : A →ₗ[ℝ] R) (u : Aˣ) (φ : ℝ) (V₁ V₂ : A) :
    τ (Ring.inverse (Real.exp φ • (u : A)) * (Real.exp φ • V₁) *
        Ring.inverse (Real.exp φ • (u : A)) * (Real.exp φ • V₂)) =
      τ (Ring.inverse (u : A) * V₁ * Ring.inverse (u : A) * V₂) := by
  have hexp : Real.exp φ ≠ 0 := (Real.exp_pos φ).ne'
  rw [ringInverse_smul_unit u hexp]
  have hcancel :
      ((Real.exp φ)⁻¹ • Ring.inverse (u : A)) * (Real.exp φ • V₁) *
          ((Real.exp φ)⁻¹ • Ring.inverse (u : A)) * (Real.exp φ • V₂) =
        Ring.inverse (u : A) * V₁ * Ring.inverse (u : A) * V₂ := by
    have hsc : Real.exp φ * ((Real.exp φ)⁻¹ * (Real.exp φ * (Real.exp φ)⁻¹)) = 1 := by
      field_simp [hexp]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hsc, one_smul]
  rw [hcancel]

/-- Strict positivity and reality of `finiteOperatorTrace D.rho` when `n ≠ 0`. -/
theorem finiteOperatorTrace_unnormalized_pos [NeZero n] (D : UnnormalizedDensityOperator n) :
    0 < (finiteOperatorTrace D.rho).re ∧ (finiteOperatorTrace D.rho).im = 0 := by
  have hsq : star (D.rpow (1 / 2)) * D.rpow (1 / 2) = D.rho := by
    rw [D.star_rpow, ← D.rpow_add]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    rw [h1, D.rpow_one]
  have hne : D.rpow (1 / 2) ≠ 0 := by
    intro h0
    have hmul : D.rpow (1 / 2) * D.rpow (-(1 / 2)) = 1 := by
      rw [← D.rpow_add]
      have hz : (1 / 2 : ℝ) + -(1 / 2) = 0 := by ring
      rw [hz, D.rpow_zero]
    rw [h0, zero_mul] at hmul
    have h10 : (0 : FiniteOperatorAlgebra n) ≠ 1 := zero_ne_one
    exact h10 hmul
  have hpos : 0 < (finiteOperatorTrace D.rho).re := by
    rw [← hsq]
    exact finiteOperatorTrace_star_mul_self_re_pos (D.rpow (1 / 2)) hne
  have him : (finiteOperatorTrace D.rho).im = 0 := by
    have hstar : star (finiteOperatorTrace D.rho) = finiteOperatorTrace D.rho := by
      rw [← finiteOperatorTrace_star, D.strictlyPositive.isSelfAdjoint.star_eq]
    have hc := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at hc
    linarith
  exact ⟨hpos, him⟩

/-- Horizontal projection transverse to the Weyl gauge ray `ℝ_{>0} · ρ̃`. -/
def weylHorizontalProj (D : UnnormalizedDensityOperator n) (X : FiniteOperatorAlgebra n) :
    FiniteOperatorAlgebra n :=
  X - ((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re) •
    (1 : FiniteOperatorAlgebra n)

theorem uncenteredBkmRealBilinForm_one_right (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) (Z : FiniteOperatorAlgebra n) :
    D.uncenteredBkmRealBilinForm h_rpow 1 Z = (finiteOperatorTrace (D.rho * Z)).re := by
  simp only [UnnormalizedDensityOperator.uncenteredBkmRealBilinForm_apply]
  have hpair : D.kuboMoriPairing 1 Z = finiteOperatorTrace (D.rho * Z) := by
    unfold UnnormalizedDensityOperator.kuboMoriPairing
    have hconst : (fun s : ℝ => D.kuboMoriIntegrand 1 Z s) =
        fun _ => finiteOperatorTrace (D.rho * Z) := by
      funext s
      unfold UnnormalizedDensityOperator.kuboMoriIntegrand
      simp only [star_one, mul_one, ← D.rpow_add]
      have hs : s + (1 - s) = 1 := by ring
      rw [hs, D.rpow_one]
    rw [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hpair]

/-- **Weyl-Ray Orthogonality**: `1` (the tangent to the Weyl gauge orbit `e^{φ} ρ̃`) is
orthogonal to `weylHorizontalProj D X` under `uncenteredBkmRealBilinForm`. -/
theorem uncenteredBkm_weyl_orthog [NeZero n] (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) (X : FiniteOperatorAlgebra n) :
    D.uncenteredBkmRealBilinForm h_rpow 1 (weylHorizontalProj D X) = 0 := by
  have hZ : (finiteOperatorTrace D.rho).re ≠ 0 :=
    (finiteOperatorTrace_unnormalized_pos D).1.ne'
  rw [uncenteredBkmRealBilinForm_one_right, weylHorizontalProj, mul_sub]
  change (finiteOperatorTraceLinear n (D.rho * X - D.rho *
      (((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re) •
        (1 : FiniteOperatorAlgebra n)))).re = 0
  rw [map_sub]
  have hsmul :
      D.rho * (((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re) •
        (1 : FiniteOperatorAlgebra n)) =
      (((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re : ℝ) : ℂ) • D.rho := by
    change D.rho *
        ((((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re : ℝ) : ℂ) •
          (1 : FiniteOperatorAlgebra n)) = _
    rw [mul_smul_comm, mul_one]
  have htr2 : finiteOperatorTrace
      ((((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re : ℝ) : ℂ) • D.rho) =
      (((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re : ℝ) : ℂ) *
        finiteOperatorTrace D.rho := by
    rw [← finiteOperatorTraceLinear_apply, (finiteOperatorTraceLinear n).map_smul,
      finiteOperatorTraceLinear_apply, smul_eq_mul]
  rw [hsmul, finiteOperatorTraceLinear_apply, finiteOperatorTraceLinear_apply, htr2,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  field_simp [hZ]
  ring

/-- **Weyl-Ray Pythagorean Split**: exact orthogonal decomposition of the uncentered BKM norm
into horizontal tangent energy plus Weyl-ray energy. -/
theorem uncenteredBkm_weyl_pythagorean [NeZero n] (D : UnnormalizedDensityOperator n)
    (h_rpow : Continuous D.rpow) (X : FiniteOperatorAlgebra n) :
    D.uncenteredBkmRealBilinForm h_rpow X X =
      D.uncenteredBkmRealBilinForm h_rpow (weylHorizontalProj D X) (weylHorizontalProj D X) +
        ((finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re) ^ 2 *
          (finiteOperatorTrace D.rho).re := by
  let α : ℝ := (finiteOperatorTrace (D.rho * X)).re / (finiteOperatorTrace D.rho).re
  have hdecomp : X = weylHorizontalProj D X + α • (1 : FiniteOperatorAlgebra n) := by
    simp [weylHorizontalProj, α]
  have horth1 : D.uncenteredBkmRealBilinForm h_rpow (α • (1 : FiniteOperatorAlgebra n))
      (weylHorizontalProj D X) = 0 := by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, uncenteredBkm_weyl_orthog, mul_zero]
  have horth2 : D.uncenteredBkmRealBilinForm h_rpow (weylHorizontalProj D X)
      (α • (1 : FiniteOperatorAlgebra n)) = 0 := by
    rw [(D.uncenteredBkmRealBilinForm_symm h_rpow).eq, horth1]
  have hray : D.uncenteredBkmRealBilinForm h_rpow (α • (1 : FiniteOperatorAlgebra n))
      (α • (1 : FiniteOperatorAlgebra n)) = α ^ 2 * (finiteOperatorTrace D.rho).re := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, uncenteredBkmRealBilinForm_one_right,
      mul_one]
    ring
  conv_lhs => rw [hdecomp]
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
    horth1, horth2, hray]
  ring

/-- Canonical trace-normalized `FaithfulDensityOperator n` associated to an unnormalized
positive-cone operator `D` (`n ≠ 0`). -/
def UnnormalizedDensityOperator.normalize [NeZero n] (D : UnnormalizedDensityOperator n) :
    FaithfulDensityOperator n where
  rho := (finiteOperatorTrace D.rho).re⁻¹ • D.rho
  strictlyPositive :=
    IsStrictlyPositive.smul (inv_pos.mpr (finiteOperatorTrace_unnormalized_pos D).1)
      D.strictlyPositive
  trace_one := by
    have hpos := finiteOperatorTrace_unnormalized_pos D
    have htr_eq : finiteOperatorTrace D.rho = ((finiteOperatorTrace D.rho).re : ℂ) :=
      Complex.ext rfl hpos.2
    change finiteOperatorTrace ((((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ) • D.rho) = 1
    rw [← finiteOperatorTraceLinear_apply, (finiteOperatorTraceLinear n).map_smul,
      finiteOperatorTraceLinear_apply, htr_eq, smul_eq_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re, inv_mul_cancel₀ hpos.1.ne', Complex.ofReal_one]

/-- **Horizontal Recovery of Normalized BKM Metric**: dividing the uncentered BKM form on
horizontal tangents by `Tr(ρ̃)` reproduces the centered/normalized BKM metric. -/
theorem uncenteredBkm_horizontal_div_trace_eq_normalized [NeZero n]
    (D : UnnormalizedDensityOperator n) (h_rpow : Continuous D.rpow)
    (D_norm : FaithfulDensityOperator n)
    (h_norm : D_norm.rho = (finiteOperatorTrace D.rho)⁻¹ • D.rho)
    (h_rpow_norm : Continuous D_norm.rpow)
    (X Y : FiniteOperatorAlgebra n) :
    D.uncenteredBkmRealBilinForm h_rpow (weylHorizontalProj D X) (weylHorizontalProj D Y) /
        (finiteOperatorTrace D.rho).re =
      D_norm.bkmRealBilinForm h_rpow_norm (weylHorizontalProj D X) (weylHorizontalProj D Y) := by
  have hpos := finiteOperatorTrace_unnormalized_pos D
  have hZ : (finiteOperatorTrace D.rho).re ≠ 0 := hpos.1.ne'
  have htr_eq : finiteOperatorTrace D.rho = ((finiteOperatorTrace D.rho).re : ℂ) :=
    Complex.ext rfl hpos.2
  have hrho_norm : D_norm.rho = (finiteOperatorTrace D.rho).re⁻¹ • D.rho := by
    rw [h_norm, htr_eq, ← Complex.ofReal_inv]
    rfl
  have hrpow_norm (s : ℝ) : D_norm.rpow s = ((finiteOperatorTrace D.rho).re ^ (-s)) • D.rpow s := by
    unfold FaithfulDensityOperator.rpow UnnormalizedDensityOperator.rpow
    rw [hrho_norm, rpow_smul_pos D.rho D.strictlyPositive (inv_pos.mpr hpos.1) s,
      Real.inv_rpow hpos.1.le, Real.rpow_neg hpos.1.le]
  have hpair :
      D_norm.kuboMoriPairing (weylHorizontalProj D X) (weylHorizontalProj D Y) =
        (((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ) •
          D.kuboMoriPairing (weylHorizontalProj D X) (weylHorizontalProj D Y) := by
    unfold FaithfulDensityOperator.kuboMoriPairing UnnormalizedDensityOperator.kuboMoriPairing
    rw [← intervalIntegral.integral_smul (((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ)]
    refine intervalIntegral.integral_congr fun s _ => ?_
    unfold FaithfulDensityOperator.kuboMoriIntegrand UnnormalizedDensityOperator.kuboMoriIntegrand
    rw [hrpow_norm s, hrpow_norm (1 - s)]
    have hmul :
        (((finiteOperatorTrace D.rho).re ^ (-s)) • D.rpow s) *
            star (weylHorizontalProj D X) *
            (((finiteOperatorTrace D.rho).re ^ (-(1 - s))) • D.rpow (1 - s)) *
            weylHorizontalProj D Y =
          (((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ) •
            (D.rpow s * star (weylHorizontalProj D X) * D.rpow (1 - s) *
              weylHorizontalProj D Y) := by
      change ((((finiteOperatorTrace D.rho).re ^ (-s) : ℝ) : ℂ) • D.rpow s) *
          star (weylHorizontalProj D X) *
          ((((finiteOperatorTrace D.rho).re ^ (-(1 - s)) : ℝ) : ℂ) • D.rpow (1 - s)) *
          weylHorizontalProj D Y = _
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 1
      rw [← Complex.ofReal_mul, ← Real.rpow_add hpos.1]
      have hexp : -(1 - s) + -s = -1 := by ring
      rw [hexp, Real.rpow_neg_one]
    rw [hmul]
    exact (finiteOperatorTraceLinear n).map_smul (((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ) _
  simp only [UnnormalizedDensityOperator.uncenteredBkmRealBilinForm_apply,
    FaithfulDensityOperator.bkmRealBilinForm_apply]
  rw [hpair]
  have hre :
      ((((finiteOperatorTrace D.rho).re⁻¹ : ℝ) : ℂ) •
          D.kuboMoriPairing (weylHorizontalProj D X) (weylHorizontalProj D Y)).re =
        (finiteOperatorTrace D.rho).re⁻¹ *
          (D.kuboMoriPairing (weylHorizontalProj D X) (weylHorizontalProj D Y)).re := by
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre, div_eq_inv_mul]

/-- Global complex `KAN` / Cholesky matrix factorization datum `K * A * N`. -/
structure MatrixKANFactor (m : Type*) [Fintype m] [DecidableEq m] [LinearOrder m] where
  K : Matrix m m ℂ
  A : Matrix m m ℂ
  N : Matrix m m ℂ
  hK : Kᴴ * K = 1
  hA_herm : Aᴴ = A
  hA_diag : ∀ i j, i ≠ j → A i j = 0
  hA_pos : ∀ i, 0 < (A i i).re ∧ (A i i).im = 0
  hN_diag : ∀ i, N i i = 1
  hN_upper : ∀ i j, j < i → N i j = 0

/-- **Global `K`-Frame Independence of the Positive-Cone Cholesky Lift**:
`(K * A * N)ᴴ * (K * A * N) = Nᴴ * (A * A) * N`. -/
theorem kan_conjTranspose_mul_eq_AN {m : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    (F : MatrixKANFactor m) :
    (F.K * F.A * F.N)ᴴ * (F.K * F.A * F.N) = F.Nᴴ * (F.A * F.A) * F.N := by
  calc
    (F.K * F.A * F.N)ᴴ * (F.K * F.A * F.N)
        = F.Nᴴ * F.Aᴴ * F.Kᴴ * (F.K * F.A * F.N) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = F.Nᴴ * F.A * (F.Kᴴ * F.K) * F.A * F.N := by
            rw [F.hA_herm]
            simp only [Matrix.mul_assoc]
    _ = F.Nᴴ * (F.A * F.A) * F.N := by
            rw [F.hK, Matrix.mul_one]
            simp only [Matrix.mul_assoc]

/-- **Strict Weyl Covariance of the `AN` Factor**: scaling `A ↦ e^{φ/2} A` scales
`Nᴴ A² N ↦ e^φ Nᴴ A² N`. -/
theorem kan_weylScale_covariant {m : Type*} [Fintype m] [DecidableEq m] [LinearOrder m]
    (F : MatrixKANFactor m) (φ : ℝ) :
    F.Nᴴ * (((Real.exp (φ / 2) : ℂ) • F.A) * ((Real.exp (φ / 2) : ℂ) • F.A)) * F.N =
      (Real.exp φ : ℂ) • (F.Nᴴ * (F.A * F.A) * F.N) := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add,
    add_halves]

/-- Direct bridge from `IwasawaRealKAN.IwasawaKAN2` (`SL(2, ℝ)`) to `MatrixKANFactor (Fin 2)`
without duplicating `IwasawaRealKAN`. -/
def toMatrixKANFactor (I : IwasawaKAN2) : MatrixKANFactor (Fin 2) where
  K := I.k.map Complex.ofReal
  A := I.a.map Complex.ofReal
  N := I.u.map Complex.ofReal
  hK := by
    ext i j
    have h := congr_fun (congr_fun I.k_orth i) j
    have h' := congrArg Complex.ofReal h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Matrix.one_apply, apply_ite] using h'
  hA_herm := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [I.a_is_diag.1, I.a_is_diag.2]
  hA_diag i j hij := by
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simp [I.a_is_diag.1]
    · simp [I.a_is_diag.2]
    · exact (hij rfl).elim
  hA_pos i := by
    fin_cases i <;> simp [I.a_pos.1, I.a_pos.2]
  hN_diag i := by
    fin_cases i <;> simp [I.u_unit.1, I.u_unit.2.1]
  hN_upper i j hji := by
    fin_cases i <;> fin_cases j <;> simp at hji ⊢
    exact I.u_unit.2.2

theorem toMatrixKANFactor_product (I : IwasawaKAN2) :
    (toMatrixKANFactor I).K * (toMatrixKANFactor I).A * (toMatrixKANFactor I).N =
      I.product.map Complex.ofReal := by
  ext i j
  simp [toMatrixKANFactor, IwasawaKAN2.product, Matrix.mul_apply]

theorem toMatrixKANFactor_conjTranspose_mul (I : IwasawaKAN2) :
    (I.product.map Complex.ofReal)ᴴ * (I.product.map Complex.ofReal) =
      (toMatrixKANFactor I).Nᴴ * ((toMatrixKANFactor I).A * (toMatrixKANFactor I).A) *
        (toMatrixKANFactor I).N := by
  rw [← toMatrixKANFactor_product]
  exact kan_conjTranspose_mul_eq_AN (toMatrixKANFactor I)

end PositiveConeWeylAndKAN

end InfoGeometry.OperatorAlgebra.PeirceTowerBKMPetzContraction
