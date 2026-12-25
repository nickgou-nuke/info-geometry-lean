/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Block

/-!
# APS / McKean-Singer Boundary Bridge

This module proves:
1. The finite-dimensional **McKean--Singer Heat Supertrace Theorem** for any
   `ℤ₂`-graded chiral Dirac operator `D = fromBlocks 0 Aᵀ A 0` on `ℝᵖ ⊕ ℝ^q`:
   `tr(γ exp(-t D²)) = (p : ℝ) - (q : ℝ) = ind_Fredholm(D)` identically for every `t : ℝ`.
2. **Exact Fredholm rank-nullity index invariance** `dim ker A - dim ker Aᵀ = p - q`.
3. **Finite-dimensional spectral eta-invariant `η(s)`** and vanishing `η(s) = 0` under
   chiral/spectral reflection symmetry `σ`, together with the APS boundary parity relation.
4. Scalar APS/McKean--Singer boundary transport corollaries.

Scope boundary: the heat operator is a finite real matrix and `η(s)` is a finite
sum. This file does not prove the analytic infinite-dimensional heat-kernel or
APS index theorem, elliptic Fredholm theory on manifolds with boundary, or
analytic continuation of an eta function. The scalar transport results remain
conditional on their displayed readout equalities.
-/

namespace InfoGeometry.Canonical.APSMcKeanSingerBoundaryBridge

/--
If the APS index readout is `bulkAhatTerm - etaCorrection`, and both the bulk
and eta terms vanish, then the analytic index vanishes.
-/
theorem analytic_index_zero_of_ahat_and_eta_vanish
    {R : Type*} [AddGroup R]
    (analyticIndex bulkAhatTerm etaCorrection : R)
    (hAPS : analyticIndex = bulkAhatTerm - etaCorrection)
    (hAhat : bulkAhatTerm = 0)
    (hEta : etaCorrection = 0) :
    analyticIndex = 0 := by
  rw [hAPS, hAhat, hEta]
  simp

/--
McKean-Singer plus APS zero-boundary readout.

If the finite supertrace is identified with the analytic index, and the APS
bulk and eta correction terms both vanish, then the finite supertrace vanishes.
-/
theorem finite_supertrace_zero_of_mckean_singer_aps_vanishing
    {R : Type*} [AddGroup R]
    (finiteSupertrace analyticIndex bulkAhatTerm etaCorrection : R)
    (hMS : finiteSupertrace = analyticIndex)
    (hAPS : analyticIndex = bulkAhatTerm - etaCorrection)
    (hAhat : bulkAhatTerm = 0)
    (hEta : etaCorrection = 0) :
    finiteSupertrace = 0 := by
  rw [hMS]
  exact analytic_index_zero_of_ahat_and_eta_vanish
    analyticIndex bulkAhatTerm etaCorrection hAPS hAhat hEta

/--
Bundled APS/McKean-Singer scalar corridor.

This is the complete closed theorem in this file: from explicit McKean-Singer
identification and explicit vanishing of the APS bulk and eta terms, both the
analytic index and the finite supertrace vanish.
-/
theorem aps_mckean_singer_boundary_capstone
    {R : Type*} [AddGroup R]
    (finiteSupertrace analyticIndex bulkAhatTerm etaCorrection : R)
    (hMS : finiteSupertrace = analyticIndex)
    (hAPS : analyticIndex = bulkAhatTerm - etaCorrection)
    (hAhat : bulkAhatTerm = 0)
    (hEta : etaCorrection = 0) :
    analyticIndex = 0 ∧ finiteSupertrace = 0 :=
  ⟨analytic_index_zero_of_ahat_and_eta_vanish
      analyticIndex bulkAhatTerm etaCorrection hAPS hAhat hEta,
    finite_supertrace_zero_of_mckean_singer_aps_vanishing
      finiteSupertrace analyticIndex bulkAhatTerm etaCorrection
      hMS hAPS hAhat hEta⟩

/-! ## Constructive Chiral Dirac, McKean--Singer Supertrace, Fredholm Index, and Eta-Invariant -/

section McKeanSingerAndEta

open scoped Matrix Matrix.Norms.Operator

/-- Odd chiral Dirac block operator `D = [[0, Aᵀ], [A, 0]]` on `ℝ^p ⊕ ℝ^q`. -/
def chiralDirac {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks 0 Aᵀ A 0

/-- `ℤ₂` chirality grading operator `γ = [[I_p, 0], [0, -I_q]]`. -/
def chiralityOp (p q : ℕ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-(1 : Matrix (Fin q) (Fin q) ℝ))

theorem chiralityOp_sq (p q : ℕ) :
    chiralityOp p q * chiralityOp p q = 1 := by
  simp [chiralityOp, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

theorem chiralityOp_anticomm_chiralDirac {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) :
    chiralityOp p q * chiralDirac A = -(chiralDirac A * chiralityOp p q) := by
  ext (i | i) (j | j) <;>
    simp [chiralityOp, chiralDirac, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]

theorem chiralDirac_sq {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) :
    chiralDirac A * chiralDirac A = Matrix.fromBlocks (Aᵀ * A) 0 0 (A * Aᵀ) := by
  simp [chiralDirac, Matrix.fromBlocks_multiply]

theorem chiralDirac_sq_pow {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) (k : ℕ) :
    (chiralDirac A * chiralDirac A) ^ k =
      Matrix.fromBlocks ((Aᵀ * A) ^ k) 0 0 ((A * Aᵀ) ^ k) := by
  induction k with
  | zero =>
      simp [Matrix.fromBlocks_one]
  | succ k ih =>
      rw [pow_succ, ih, chiralDirac_sq, Matrix.fromBlocks_multiply]
      simp [pow_succ]

private lemma mul_transpose_mul_pow {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) (k : ℕ) :
    A * (Aᵀ * A) ^ k = (A * Aᵀ) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        A * (Aᵀ * A) ^ (k + 1)
            = A * ((Aᵀ * A) ^ k * (Aᵀ * A)) := by rw [pow_succ]
        _ = (A * (Aᵀ * A) ^ k) * (Aᵀ * A) := by rw [← Matrix.mul_assoc]
        _ = ((A * Aᵀ) ^ k * A) * (Aᵀ * A) := by rw [ih]
        _ = (A * Aᵀ) ^ k * (A * Aᵀ) * A := by simp only [Matrix.mul_assoc]
        _ = (A * Aᵀ) ^ (k + 1) * A := by rw [pow_succ]

private lemma trace_fromBlocks_diag {p q : ℕ}
    (B : Matrix (Fin p) (Fin p) ℝ) (D : Matrix (Fin q) (Fin q) ℝ) :
    Matrix.trace (Matrix.fromBlocks B 0 0 D) = Matrix.trace B + Matrix.trace D := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]

/-- All positive powers `(D²)^(k+1)` have zero heat supertrace `tr(γ (D²)^(k+1)) = 0`. -/
theorem mckean_singer_pow_supertrace_zero {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (k : ℕ) :
    Matrix.trace (chiralityOp p q * (chiralDirac A * chiralDirac A) ^ (k + 1)) = 0 := by
  rw [chiralDirac_sq_pow, chiralityOp, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    Matrix.neg_mul]
  rw [trace_fromBlocks_diag, Matrix.trace_neg]
  have htr : Matrix.trace ((Aᵀ * A) ^ (k + 1)) = Matrix.trace ((A * Aᵀ) ^ (k + 1)) := by
    calc
      Matrix.trace ((Aᵀ * A) ^ (k + 1))
          = Matrix.trace (((Aᵀ * A) ^ k * Aᵀ) * A) := by
              rw [pow_succ, ← Matrix.mul_assoc]
      _ = Matrix.trace (A * ((Aᵀ * A) ^ k * Aᵀ)) :=
              Matrix.trace_mul_comm ((Aᵀ * A) ^ k * Aᵀ) A
      _ = Matrix.trace ((A * (Aᵀ * A) ^ k) * Aᵀ) := by rw [← Matrix.mul_assoc]
      _ = Matrix.trace (((A * Aᵀ) ^ k * A) * Aᵀ) := by rw [mul_transpose_mul_pow]
      _ = Matrix.trace ((A * Aᵀ) ^ (k + 1)) := by
              rw [Matrix.mul_assoc, ← pow_succ]
  rw [htr, add_neg_cancel]

/-- **McKean--Singer Heat Supertrace Theorem**: for every `t : ℝ`,
`tr(γ · exp(-t D²)) = p - q`. -/
theorem mckean_singer_heat_supertrace_eq_dim_diff {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    Matrix.trace (chiralityOp p q * NormedSpace.exp (-t • (chiralDirac A * chiralDirac A))) =
      (p : ℝ) - (q : ℝ) := by
  let fHom : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ →+ ℝ :=
    { toFun := fun M => Matrix.trace (chiralityOp p q * M)
      map_zero' := by simp
      map_add' := fun M N => by rw [Matrix.mul_add, Matrix.trace_add] }
  have hf_cont : Continuous fHom := by
    change Continuous fun M : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ =>
      Matrix.trace (chiralityOp p q * M)
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact continuous_const.mul ((continuous_apply i).comp (continuous_apply j))
  have hexp_sum :
      HasSum
        (fun k : ℕ =>
          ((Nat.factorial k : ℝ)⁻¹) • (-t • (chiralDirac A * chiralDirac A)) ^ k)
        (NormedSpace.exp (-t • (chiralDirac A * chiralDirac A))) := by
    rw [NormedSpace.exp_eq_tsum ℝ]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ)
      (-t • (chiralDirac A * chiralDirac A))).hasSum
  have htr_sum :
      HasSum
        (fun k : ℕ =>
          fHom (((Nat.factorial k : ℝ)⁻¹) • (-t • (chiralDirac A * chiralDirac A)) ^ k))
        (fHom (NormedSpace.exp (-t • (chiralDirac A * chiralDirac A)))) :=
    hexp_sum.map fHom hf_cont
  change fHom (NormedSpace.exp (-t • (chiralDirac A * chiralDirac A))) = (p : ℝ) - (q : ℝ)
  rw [← htr_sum.tsum_eq, tsum_eq_single 0]
  · simp [fHom, chiralityOp, trace_fromBlocks_diag, sub_eq_add_neg]
  · intro k hk
    rcases Nat.exists_eq_succ_of_ne_zero hk with ⟨m, rfl⟩
    have hpow :
        (-t • (chiralDirac A * chiralDirac A)) ^ (m + 1) =
          (-t) ^ (m + 1) • (chiralDirac A * chiralDirac A) ^ (m + 1) := by
      rw [smul_pow]
    simp only [fHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hpow, smul_smul,
      Algebra.mul_smul_comm, Matrix.trace_smul, mckean_singer_pow_supertrace_zero, smul_zero]

/-- **Exact Finite-Dimensional Fredholm / Rank-Nullity Index**:
`dim ker A - dim ker Aᵀ = p - q`. -/
theorem fredholm_index_eq_dim_diff {p q : ℕ} (A : Matrix (Fin q) (Fin p) ℝ) :
    (Module.finrank ℝ (LinearMap.ker A.mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) : ℤ) =
      (p : ℤ) - (q : ℤ) := by
  have h1 : A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = p := by
    have hr := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    simpa [Matrix.rank, Module.finrank_pi] using hr
  have h2 : Aᵀ.rank + Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) = q := by
    have hr := LinearMap.finrank_range_add_finrank_ker Aᵀ.mulVecLin
    simpa [Matrix.rank, Module.finrank_pi] using hr
  have hrt : Aᵀ.rank = A.rank := Matrix.rank_transpose A
  omega

/-- **Full McKean--Singer Index Theorem**:
`tr(γ · exp(-t D²)) = dim ker A - dim ker Aᵀ` for every `t : ℝ`. -/
theorem mckean_singer_heat_supertrace_eq_fredholm_index {p q : ℕ}
    (A : Matrix (Fin q) (Fin p) ℝ) (t : ℝ) :
    Matrix.trace (chiralityOp p q * NormedSpace.exp (-t • (chiralDirac A * chiralDirac A))) =
      ((Module.finrank ℝ (LinearMap.ker A.mulVecLin) : ℤ) -
        (Module.finrank ℝ (LinearMap.ker Aᵀ.mulVecLin) : ℤ) : ℝ) := by
  rw [mckean_singer_heat_supertrace_eq_dim_diff A t]
  have hz := fredholm_index_eq_dim_diff A
  have hr := congrArg (Int.cast : ℤ → ℝ) hz
  simpa [eq_comm] using hr

/-- Finite spectral eta-invariant `η(s) = ∑_{λ ≠ 0} sign(λ) |λ|^{-s}`. -/
noncomputable def spectralEta {n : ℕ} (ev : Fin n → ℝ) (s : ℝ) : ℝ :=
  ∑ i : Fin n, if ev i = 0 then 0 else (if 0 < ev i then (1 : ℝ) else -1) * |ev i| ^ (-s)

/-- At `s = 0`, `η(0) = #{λ > 0} - #{λ < 0}`. -/
theorem spectralEta_zero_eq_asymmetry {n : ℕ} (ev : Fin n → ℝ) :
    spectralEta ev 0 =
      ((Finset.univ.filter fun i => 0 < ev i).card : ℝ) -
        ((Finset.univ.filter fun i => ev i < 0).card : ℝ) := by
  simp only [spectralEta, neg_zero, Real.rpow_zero, mul_one,
    Finset.card_filter, Nat.cast_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (ev i) 0 with hneg | hz | hpos
  · simp [hneg.ne, hneg.not_gt, hneg]
  · simp [hz]
  · have hnot : ¬ ev i < 0 := lt_asymm hpos
    simp [hpos.ne', hpos, hnot]

/-- Spectral reflection symmetry `ev(σ i) = -ev i` forces `η(s) = 0` identically for all `s`. -/
theorem spectralEta_vanishes_of_symmetric_spectrum {n : ℕ} (ev : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (hσ : ∀ i, ev (σ i) = -ev i) (s : ℝ) :
    spectralEta ev s = 0 := by
  have hneg : spectralEta ev s = -spectralEta ev s := by
    calc spectralEta ev s
        = ∑ i : Fin n,
            if ev (σ i) = 0 then 0
            else (if 0 < ev (σ i) then (1 : ℝ) else -1) * |ev (σ i)| ^ (-s) := by
              rw [spectralEta, ← Equiv.sum_comp σ]
      _ = ∑ i : Fin n,
            -(if ev i = 0 then 0
              else (if 0 < ev i then (1 : ℝ) else -1) * |ev i| ^ (-s)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hσ i, abs_neg]
              rcases lt_trichotomy (ev i) 0 with hlt | hz | hgt
              · simp [hlt.ne, neg_pos.mpr hlt, hlt.not_gt]
              · simp [hz]
              · have hnot : ¬ 0 < -ev i := by linarith
                simp [hgt.ne', hgt, hnot]
      _ = -spectralEta ev s := by rw [Finset.sum_neg_distrib, spectralEta]
  linarith

/-- APS boundary parity identity: `2 #{λ < 0} + dim ker = n - η(0)`. -/
theorem aps_boundary_eta_parity {n : ℕ} (ev : Fin n → ℝ) :
    2 * ((Finset.univ.filter fun i => ev i < 0).card : ℝ) +
        ((Finset.univ.filter fun i => ev i = 0).card : ℝ) =
      (n : ℝ) - spectralEta ev 0 := by
  rw [spectralEta_zero_eq_asymmetry]
  have hpart :
      (Finset.univ.filter fun i => 0 < ev i).card +
        (Finset.univ.filter fun i => ev i = 0).card +
        (Finset.univ.filter fun i => ev i < 0).card = n := by
    have hsum : ∑ _i : Fin n, (1 : ℕ) = n := by simp
    have hsplit : ∀ i : Fin n,
        ((if 0 < ev i then 1 else 0) + (if ev i = 0 then 1 else 0) +
          (if ev i < 0 then 1 else 0)) = (1 : ℕ) := fun i => by
      rcases lt_trichotomy (ev i) 0 with hneg | hz | hpos
      · simp [hneg, hneg.ne, hneg.not_gt]
      · simp [hz]
      · have hnot : ¬ ev i < 0 := lt_asymm hpos
        simp [hpos, hpos.ne', hnot]
    calc (Finset.univ.filter fun i => 0 < ev i).card +
          (Finset.univ.filter fun i => ev i = 0).card +
          (Finset.univ.filter fun i => ev i < 0).card
        = ∑ i : Fin n, ((if 0 < ev i then 1 else 0) + (if ev i = 0 then 1 else 0) +
            (if ev i < 0 then 1 else 0)) := by
            simp only [Finset.card_filter, Finset.sum_add_distrib]
      _ = ∑ _i : Fin n, (1 : ℕ) := Finset.sum_congr rfl fun i _ => hsplit i
      _ = n := hsum
  have hpartR :
      ((Finset.univ.filter fun i => 0 < ev i).card : ℝ) +
        ((Finset.univ.filter fun i => ev i = 0).card : ℝ) +
        ((Finset.univ.filter fun i => ev i < 0).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart
  linarith

end McKeanSingerAndEta

end InfoGeometry.Canonical.APSMcKeanSingerBoundaryBridge
