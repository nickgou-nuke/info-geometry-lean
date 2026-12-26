/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
import InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
import InfoGeometry.Physics.AdelicDrazinKuboBerezinian
import InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
import InfoGeometry.Canonical.ArithmeticExplicitFormulaNormalization
import InfoGeometry.Canonical.PrimeMellinJetSynthesis
import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false

/-!
# Adelic Determinantal Scheme–Mellin Sampling–Weil Faithfulness Correspondence

This module formalizes Section 12 of the Adelic Smith–Drazin–Kubo–Mori–Berezinian program,
connecting integral positive-power Mellin–Vandermonde sampling lattices directly to:

1. **Integral positive-power Mellin–Vandermonde sampling matrix** `mellinPowerMatrix a M` with
   exact determinant `(∏ i, ∏ j ∈ Ioi i, (a j - a i)) * (∏ j, a j)` and exact nonvanishing
   criterion `Function.Injective a ∧ ∀ j, a j ≠ 0`.
2. **Nonvanishing determinantal ideals, exact prime-valuation decomposition, & good-prime
   unramified separation:** exact `divisor`, `minorLoss`, and `minorHeight` formulas on the
   square top block, rectangular divisibility/valuation upper bounds, and mod-`p` nonvanishing via
   `primePower_minor_threshold` at every prime not dividing the nodes or pairwise differences.
3. **Integral Drazin curvature-seed composition & strictly positive real Mellin weights:**
   multiplicative divisor/height laws and additive prime-loss laws for `mellinPowerMatrix a M * C`
   (`C.det ≠ 0`), plus real injectivity after scaling rows by any nonzero real weight vector
   (in particular `PrimeMellinJetSynthesis.scale`).
4. **Mellin–Determinantal Weil faithfulness correspondence:** unconditional reduction of relative
   faithfulness (`Transverse S T`) and the conditional Weil positivity equivalence
   `(∀ v, 0 ≤ twisted B S T v) ↔ T = LinearMap.id` from a single integral Mellin–Drazin odd chart.

## Honest Scope Boundary
The global explicit-formula test realization (`ArithmeticExplicitFormulaNormalization.OddTestRealization`)
remains an independently supplied hypothesis (Obligation 5). Neither nonvanishing determinantal
ideals nor nonnegative adelic heights prove global Weil positivity or the Riemann Hypothesis.
-/

namespace InfoGeometry.Canonical.AdelicDeterminantalMellinSampling

noncomputable section

open InfoGeometry.Arithmetic.IntegralDeterminantalIdeal
open InfoGeometry.Arithmetic.SmithAdelicSynthesisHeight
open InfoGeometry.Physics.AdelicDrazinKuboBerezinian
open InfoGeometry.Canonical
open InfoGeometry.Canonical.SynthesisFaithfulnessCriterion
open scoped BigOperators

/-! ## 1. Integral Positive-Power Mellin–Vandermonde Sampling Matrix & Exact Determinant -/

/-- Integral positive-power Mellin–Vandermonde sampling matrix with entries `a j ^ (m + 1)`. -/
def mellinPowerMatrix {k : ℕ} (a : Fin k → ℤ) (M : ℕ) : Matrix (Fin M) (Fin k) ℤ :=
  Matrix.of fun m j => a j ^ (m.val + 1)

/-- The square positive-power Mellin matrix factors as `(vandermonde a)ᵀ * diagonal a`. -/
theorem mellinPowerMatrix_square_eq_vandermonde_mul_diagonal {k : ℕ} (a : Fin k → ℤ) :
    mellinPowerMatrix a k = (Matrix.vandermonde a).transpose * Matrix.diagonal a := by
  ext m j
  simp [mellinPowerMatrix, Matrix.mul_diagonal, Matrix.vandermonde_apply, pow_succ]

/-- Taking the first `k` rows of `mellinPowerMatrix a M` recovers `mellinPowerMatrix a k`. -/
theorem mellinPowerMatrix_submatrix_top {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M) :
    (mellinPowerMatrix a M).submatrix (Fin.castLE hM) id = mellinPowerMatrix a k := by
  ext m j
  rfl

/-- Exact determinant of the square positive-power Mellin–Vandermonde matrix. -/
theorem det_mellinPowerMatrix {k : ℕ} (a : Fin k → ℤ) :
    (mellinPowerMatrix a k).det =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i)) * (∏ j : Fin k, a j) := by
  rw [mellinPowerMatrix_square_eq_vandermonde_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]

/-- Exact nonvanishing criterion: distinct nonzero integral Mellin nodes. -/
theorem det_mellinPowerMatrix_ne_zero_iff {k : ℕ} (a : Fin k → ℤ) :
    (mellinPowerMatrix a k).det ≠ 0 ↔ Function.Injective a ∧ ∀ j : Fin k, a j ≠ 0 := by
  rw [mellinPowerMatrix_square_eq_vandermonde_mul_diagonal, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_diagonal, mul_ne_zero_iff,
    Matrix.det_vandermonde_ne_zero_iff, Finset.prod_ne_zero_iff]
  simp

/-- Top `k`-minor of a rectangular Mellin sampling matrix (`k ≤ M`) is nonzero for distinct
    nonzero integral nodes. -/
theorem mellinPowerMatrix_top_minor_ne_zero {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) :
    ((mellinPowerMatrix a M).submatrix (Fin.castLE hM) id).det ≠ 0 := by
  rw [mellinPowerMatrix_submatrix_top a hM]
  exact (det_mellinPowerMatrix_ne_zero_iff a).mpr ⟨hinj, hne⟩

/-! ## 2. Determinantal Ideals, Prime-Valuation Decomposition, & Good-Prime Separation -/

/-- The `k`-th determinantal divisor of `mellinPowerMatrix a M` divides the top-block determinant. -/
theorem mellinPowerMatrix_divisor_dvd_det {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M) :
    divisor (mellinPowerMatrix a M) k ∣ (mellinPowerMatrix a k).det.natAbs := by
  have hmem : (mellinPowerMatrix a k).det ∈ determinantalIdeal (mellinPowerMatrix a M) k := by
    rw [← mellinPowerMatrix_submatrix_top a hM]
    exact minor_mem (mellinPowerMatrix a M) k (Fin.castLE hM) id
  have hle : Ideal.span ({(mellinPowerMatrix a k).det} : Set ℤ) ≤
      determinantalIdeal (mellinPowerMatrix a M) k :=
    Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem)
  simpa [divisor, norm_span] using norm_dvd_of_le _ _ hle

/-- Nonvanishing of the `k`-th determinantal divisor for distinct nonzero nodes (`k ≤ M`). -/
theorem mellinPowerMatrix_divisor_ne_zero {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) :
    divisor (mellinPowerMatrix a M) k ≠ 0 := by
  intro h0
  have hdvd := mellinPowerMatrix_divisor_dvd_det a hM
  rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
  exact (det_mellinPowerMatrix_ne_zero_iff a).mpr ⟨hinj, hne⟩ hdvd

/-- Exact determinantal divisor of the square Mellin–Vandermonde matrix. -/
theorem mellinPowerMatrix_square_divisor {k : ℕ} (a : Fin k → ℤ) :
    divisor (mellinPowerMatrix a k) k =
      (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i).natAbs) *
        (∏ j : Fin k, (a j).natAbs) := by
  rw [divisor_top, det_mellinPowerMatrix, Int.natAbs_mul, Int.natAbs_prod, Int.natAbs_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => Int.natAbs_prod _ _

/-- Exact adelic prime-valuation decomposition on the square Mellin–Vandermonde block. -/
theorem mellinPowerMatrix_square_minorLoss {k : ℕ} (a : Fin k → ℤ) (p : ℕ)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) :
    minorLoss (mellinPowerMatrix a k) k p =
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, localLoss (a j - a i).natAbs p) +
        ∑ j : Fin k, localLoss (a j).natAbs p := by
  have hdiff_ne : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, (a j - a i).natAbs ≠ 0 := by
    intro i j hj h0
    have heq : a j = a i := sub_eq_zero.mp (Int.natAbs_eq_zero.mp h0)
    exact (Finset.mem_Ioi.mp hj).ne' (hinj heq)
  have hprod_diff_ne : (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => hdiff_ne i j hj
  have ha_ne : ∀ j : Fin k, (a j).natAbs ≠ 0 := fun j => Int.natAbs_ne_zero.mpr (hne j)
  have hprod_a_ne : (∏ j : Fin k, (a j).natAbs) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => ha_ne j
  unfold minorLoss
  rw [mellinPowerMatrix_square_divisor, localLoss_mul _ _ p hprod_diff_ne hprod_a_ne,
    localLoss_prod (fun j : Fin k => (a j).natAbs) ha_ne p]
  congr 1
  rw [localLoss_prod (fun i : Fin k => ∏ j ∈ Finset.Ioi i, (a j - a i).natAbs)
    (fun i => Finset.prod_ne_zero_iff.mpr fun j hj => hdiff_ne i j hj) p]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold localLoss
  rw [Nat.factorization_prod (fun j hj => hdiff_ne i j hj)]
  simp

/-- Upper bound on prime valuation loss for rectangular Mellin sampling matrices (`k ≤ M`). -/
theorem mellinPowerMatrix_minorLoss_le {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M) (p : ℕ)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) :
    minorLoss (mellinPowerMatrix a M) k p ≤
      (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, localLoss (a j - a i).natAbs p) +
        ∑ j : Fin k, localLoss (a j).natAbs p := by
  rw [← mellinPowerMatrix_square_minorLoss a p hinj hne]
  have hd_ne : divisor (mellinPowerMatrix a M) k ≠ 0 :=
    mellinPowerMatrix_divisor_ne_zero a hM hinj hne
  have hsq_ne : (mellinPowerMatrix a k).det.natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr ((det_mellinPowerMatrix_ne_zero_iff a).mpr ⟨hinj, hne⟩)
  have hdvd : divisor (mellinPowerMatrix a M) k ∣ divisor (mellinPowerMatrix a k) k := by
    rw [divisor_top]
    exact mellinPowerMatrix_divisor_dvd_det a hM
  have hsq_div_ne : divisor (mellinPowerMatrix a k) k ≠ 0 := by
    rwa [divisor_top]
  exact (Nat.factorization_le_iff_dvd hd_ne hsq_div_ne).mpr hdvd p

/-- Good-prime unramified separation: if a prime `p` divides neither any node `a j` nor any
    pairwise difference `a j - a i` (`i ≠ j`), then the `k`-th prime loss vanishes at `p` and
    not all `k`-minors vanish modulo `p`. -/
theorem mellinPowerMatrix_unramified_mod_prime {k M : ℕ} (a : Fin k → ℤ) (hM : k ≤ M)
    (p : ℕ) (hp : Nat.Prime p)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0)
    (hdiv_node : ∀ j : Fin k, ¬ (p : ℤ) ∣ a j)
    (hdiv_diff : ∀ i j : Fin k, i ≠ j → ¬ (p : ℤ) ∣ (a j - a i)) :
    minorLoss (mellinPowerMatrix a M) k p = 0 ∧
      ¬ (∀ (r : Fin k → Fin M) (c : Fin k → Fin k),
        (((mellinPowerMatrix a M).map (Int.castRingHom (ZMod p))).submatrix r c).det = 0) := by
  have hloss_zero : minorLoss (mellinPowerMatrix a M) k p = 0 := by
    have hle := mellinPowerMatrix_minorLoss_le a hM p hinj hne
    have hzero_node : ∀ j : Fin k, localLoss (a j).natAbs p = 0 := fun j =>
      Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hdiv_node j (Int.natCast_dvd.mpr hd)
    have hzero_diff : ∀ i : Fin k, ∀ j ∈ Finset.Ioi i, localLoss (a j - a i).natAbs p = 0 :=
      fun i j hj => Nat.factorization_eq_zero_of_not_dvd fun hd =>
        hdiv_diff i j (Finset.mem_Ioi.mp hj).ne (Int.natCast_dvd.mpr hd)
    have hsum1 : (∑ i : Fin k, ∑ j ∈ Finset.Ioi i, localLoss (a j - a i).natAbs p) = 0 :=
      Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => hzero_diff i j hj
    have hsum2 : (∑ j : Fin k, localLoss (a j).natAbs p) = 0 :=
      Finset.sum_eq_zero fun j _ => hzero_node j
    omega
  refine ⟨hloss_zero, ?_⟩
  have hD : divisor (mellinPowerMatrix a M) k ≠ 0 :=
    mellinPowerMatrix_divisor_ne_zero a hM hinj hne
  intro hall
  have hdvd : p ∣ divisor (mellinPowerMatrix a M) k :=
    (minors_modulus_iff (mellinPowerMatrix a M) k p).mp hall
  have h1le : 1 ≤ minorLoss (mellinPowerMatrix a M) k p :=
    (hp.pow_dvd_iff_le_factorization hD).mp (by simpa [pow_one] using hdvd)
  omega

/-- Exact adelic height formula for the square Mellin–Vandermonde sampling matrix. -/
theorem mellinPowerMatrix_square_height {k : ℕ} (a : Fin k → ℤ) :
    minorHeight (mellinPowerMatrix a k) k =
      primeBudget
        ((∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (a j - a i).natAbs) *
          (∏ j : Fin k, (a j).natAbs)) := by
  rw [minorHeight_primeBudget, mellinPowerMatrix_square_divisor]

/-! ## 3. Integral Drazin Seed Composition & Positive Mellin Weight Compatibility -/

/-- Taking the top `k` rows of `mellinPowerMatrix a M * C` recovers `mellinPowerMatrix a k * C`. -/
theorem mellinSeed_submatrix_top {k M : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M) :
    (mellinPowerMatrix a M * C).submatrix (Fin.castLE hM) id = mellinPowerMatrix a k * C := by
  ext m j
  simp [Matrix.submatrix_apply, Matrix.mul_apply, mellinPowerMatrix]

/-- Nonvanishing of the top `k`-minor of a Mellin–Drazin seed composite (`C.det ≠ 0`). -/
theorem mellinSeed_top_minor_ne_zero {k M : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0) :
    ((mellinPowerMatrix a M * C).submatrix (Fin.castLE hM) id).det ≠ 0 := by
  rw [mellinSeed_submatrix_top a C hM, Matrix.det_mul]
  exact mul_ne_zero ((det_mellinPowerMatrix_ne_zero_iff a).mpr ⟨hinj, hne⟩) hC

/-- Multiplicativity of the top determinantal divisor under an integral Drazin seed `C`. -/
theorem mellinSeed_square_divisor {k : ℕ} (a : Fin k → ℤ) (C : Matrix (Fin k) (Fin k) ℤ) :
    divisor (mellinPowerMatrix a k * C) k = divisor (mellinPowerMatrix a k) k * C.det.natAbs := by
  rw [divisor_top, divisor_top, Matrix.det_mul, Int.natAbs_mul]

/-- Additivity of prime valuation loss under composition with a nonsingular integral seed `C`. -/
theorem mellinSeed_square_minorLoss {k : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (p : ℕ)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0) :
    minorLoss (mellinPowerMatrix a k * C) k p =
      minorLoss (mellinPowerMatrix a k) k p + localLoss C.det.natAbs p := by
  have hM_ne : divisor (mellinPowerMatrix a k) k ≠ 0 :=
    mellinPowerMatrix_divisor_ne_zero a le_rfl hinj hne
  have hC_ne : C.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hC
  unfold minorLoss
  rw [mellinSeed_square_divisor, localLoss_mul _ _ p hM_ne hC_ne]

/-- Additivity of adelic height under composition with a nonsingular integral seed `C`. -/
theorem mellinSeed_square_height {k : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0) :
    minorHeight (mellinPowerMatrix a k * C) k =
      minorHeight (mellinPowerMatrix a k) k + height C.det.natAbs := by
  have hM_ne : divisor (mellinPowerMatrix a k) k ≠ 0 :=
    mellinPowerMatrix_divisor_ne_zero a le_rfl hinj hne
  have hC_ne : C.det.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hC
  unfold minorHeight
  rw [mellinSeed_square_divisor, height_mul _ _ hM_ne hC_ne]

/-- Row scaling by any nowhere-zero real weight vector preserves minor-certified injectivity. -/
theorem weighted_realMatrix_injective_of_minor {k M : ℕ}
    (A : Matrix (Fin M) (Fin k) ℤ) (r : Fin k → Fin M)
    (hA : (A.submatrix r id).det ≠ 0)
    (w : Fin M → ℝ) (hw : ∀ m : Fin M, w m ≠ 0) :
    Function.Injective (Matrix.diagonal w * realMatrix A).mulVecLin := by
  intro x y hxy
  have hsub : (Matrix.diagonal w * realMatrix A).mulVec (x - y) = 0 := by
    have hlin : (Matrix.diagonal w * realMatrix A).mulVecLin (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    exact hlin
  have hA0 : (realMatrix A).mulVecLin (x - y) = 0 := by
    ext m
    have hm := congrFun hsub m
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal] at hm
    exact (mul_eq_zero.mp hm).resolve_left (hw m)
  have hinj := real_synthesis_injective_of_minor k A r hA
  exact sub_eq_zero.mp (hinj (by simpa using hA0))

/-- Strictly positive Mellin weights preserve injectivity of `mellinPowerMatrix a M * C`. -/
theorem mellinSeed_weighted_injective {k M : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0)
    (w : Fin M → ℝ) (hw : ∀ m : Fin M, 0 < w m) :
    Function.Injective (Matrix.diagonal w * realMatrix (mellinPowerMatrix a M * C)).mulVecLin :=
  weighted_realMatrix_injective_of_minor (mellinPowerMatrix a M * C) (Fin.castLE hM)
    (mellinSeed_top_minor_ne_zero a C hM hinj hne hC) w (fun m => (hw m).ne')

/-- Direct bridge to `PrimeMellinJetSynthesis.scale`: actual von Mangoldt Mellin–Taylor weights
    preserve injectivity of any integral Mellin–Drazin sampling matrix (`k ≤ M`). -/
theorem mellinSeed_primeScale_injective {k M : ℕ} (a : Fin k → ℤ)
    (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0)
    (p : {p : ℕ // p.Prime}) (j : ℕ) :
    Function.Injective
      (Matrix.diagonal (fun m : Fin M => PrimeMellinJetSynthesis.scale (p, m.val, j)) *
        realMatrix (mellinPowerMatrix a M * C)).mulVecLin :=
  mellinSeed_weighted_injective a C hM hinj hne hC _
    (fun m => PrimeMellinJetSynthesis.scale_pos (p, m.val, j))

/-! ## 4. Mellin–Determinantal Weil Faithfulness Correspondence -/

section WeilFaithfulness

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Relative faithfulness (`Transverse S T`) certified by a weighted integral Mellin–Drazin
    sampling matrix on the reflection-odd coordinate chart. -/
theorem mellin_weighted_relative_faithfulness {k M : ℕ}
    (T : V →ₗ[ℝ] V) (S : V →ₗ[ℝ] (Fin M → ℝ))
    (O : (Fin k → ℝ) →ₗ[ℝ] V)
    (a : Fin k → ℤ) (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0)
    (w : Fin M → ℝ) (hw : ∀ m : Fin M, 0 < w m)
    (hcover : ∀ v, ∃ u, O u = v - T v)
    (hrealize : ∀ u, S (O u) =
      (Matrix.diagonal w * realMatrix (mellinPowerMatrix a M * C)).mulVecLin u) :
    Transverse S T := by
  intro v hv
  obtain ⟨u, hu⟩ := hcover v
  have hz : (Matrix.diagonal w * realMatrix (mellinPowerMatrix a M * C)).mulVecLin u = 0 := by
    rw [← hrealize, hu, hv]
  have hu0 : u = 0 :=
    mellinSeed_weighted_injective a C hM hinj hne hC w hw (by simpa using hz)
  rw [← hu, hu0, map_zero]

/-- Conditional Weil positivity equivalence for any faithful pairing `B` on weighted Mellin
    observables, certified by distinct nonzero integral nodes and a nonsingular seed `C`. -/
theorem mellin_weighted_weil_positive_iff {k M : ℕ}
    (T : V →ₗ[ℝ] V) (hT : ∀ v, T (T v) = v)
    (S : V →ₗ[ℝ] (Fin M → ℝ))
    (O : (Fin k → ℝ) →ₗ[ℝ] V)
    (a : Fin k → ℤ) (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0)
    (w : Fin M → ℝ) (hw : ∀ m : Fin M, 0 < w m)
    (hcover : ∀ v, ∃ u, O u = v - T v)
    (hrealize : ∀ u, S (O u) =
      (Matrix.diagonal w * realMatrix (mellinPowerMatrix a M * C)).mulVecLin u)
    (B : (Fin M → ℝ) → (Fin M → ℝ) → ℝ)
    (hzero : B 0 0 = 0) (hneg : ∀ x y, B x (-y) = -B x y)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) :
    (∀ v, 0 ≤ twisted B S T v) ↔ T = LinearMap.id :=
  transverse_twisted_nonneg_iff B hzero hneg hpos S T hT
    (mellin_weighted_relative_faithfulness T S O a C hM hinj hne hC w hw hcover hrealize)

/-- Global conditional reflection-rigidity theorem bridging to
    `ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id`. The arithmetic
    explicit-formula realization `E` (Obligation 5) is explicitly required as an independent
    hypothesis. -/
theorem mellin_adelic_weil_reflection {I Test : Type*} {k M : ℕ}
    (T : V →ₗ[ℝ] V) (hT : ∀ v, T (T v) = v)
    (S : I → V →ₗ[ℝ] (Fin M → ℝ))
    (B : I → (Fin M → ℝ) → (Fin M → ℝ) → ℝ)
    (Weil : Test → ℝ)
    (E : ArithmeticExplicitFormulaNormalization.OddTestRealization T S B Weil)
    (hneg : ∀ i x y, B i x (-y) = -B i x y)
    (hpos : ∀ i x, x ≠ 0 → 0 < B i x x)
    (i₀ : I) (O : (Fin k → ℝ) →ₗ[ℝ] V)
    (a : Fin k → ℤ) (C : Matrix (Fin k) (Fin k) ℤ) (hM : k ≤ M)
    (hinj : Function.Injective a) (hne : ∀ j : Fin k, a j ≠ 0) (hC : C.det ≠ 0)
    (w : Fin M → ℝ) (hw : ∀ m : Fin M, 0 < w m)
    (hcover : ∀ v, ∃ u, O u = v - T v)
    (hrealize : ∀ u, S i₀ (O u) =
      (Matrix.diagonal w * realMatrix (mellinPowerMatrix a M * C)).mulVecLin u)
    (hw_nonneg : ∀ g, 0 ≤ Weil g) :
    T = LinearMap.id := by
  apply ArithmeticExplicitFormulaNormalization.weil_positivity_implies_reflection_id
    T hT S B Weil E hneg hpos _ hw_nonneg
  intro v hv
  exact mellin_weighted_relative_faithfulness T (S i₀) O a C hM hinj hne hC w hw hcover hrealize
    v (hv i₀)

end WeilFaithfulness

end

end InfoGeometry.Canonical.AdelicDeterminantalMellinSampling
