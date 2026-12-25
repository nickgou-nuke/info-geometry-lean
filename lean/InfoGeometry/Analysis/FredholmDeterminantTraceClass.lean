/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
public import InfoGeometry.Analysis.RelativeFredholmDeterminant
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

/-!
# Infinite-Dimensional Trace-Class Fredholm Determinants

This module constructs the trace norm `‖·‖₁`, finite-rank approximation, finite-rank Fredholm
determinants bridging to `InfoGeometry.Analysis.RelativeFredholmDeterminant`, and the
unconditional infinite-dimensional trace-class Fredholm determinant `fredholmDet` on an
arbitrary complex Hilbert space `H`:

1. **Finite-Rank Operators & Trace Norm `traceNorm`:**
   - `IsFiniteRank F` characterized as finite sums of `InnerProductSpace.rankOne`,
     proving `IsFiniteRank F → F ∈ traceClassIdeal H` and closure under `adjoint` and
     two-sided bounded multiplication.
   - `traceNorm K := hsNormSq (sqrtAbsOp K)` with `‖opTrace (V * K)‖ ≤ ‖V‖ * traceNorm K`,
     triangle inequality, ideal bounds `‖A * K‖₁ ≤ ‖A‖ * ‖K‖₁`, `‖K * A‖₁ ≤ ‖K‖₁ * ‖A‖`,
     `‖K‖ ≤ ‖K‖₁`, `‖K‖₁ = 0 ↔ K = 0`, and `traceNorm` convergence `P_s K P_s → K`.
2. **Finite-Rank Fredholm Determinant & `RelativeFredholmDeterminant` Bridge:**
   - `finRankDetOneAdd F` (independent of containing finite-dimensional subspace `V` via
     `LinearMap.det_eq_det_mul_det`).
   - `finRankDetOneAdd_mul`, `finRankDetOneAdd_sylvester` (via
     `RelativeFredholmDeterminant.sylvester_det_eq`), `finRankDetOneAdd_feshbach_reduction`
     (via `RelativeFredholmDeterminant.feshbach_det_reduction`), and
     `finRankDetOneAdd_ne_zero_iff_isUnit`.
   - Hadamard's determinant inequality `‖f.det‖ ≤ ∏ i, ‖f (b i)‖`, exponential bound
     `‖finRankDetOneAdd F‖ ≤ Real.exp (traceNorm F)`, and Lipschitz bound
     `‖finRankDetOneAdd F₁ - finRankDetOneAdd F₂‖ ≤ ‖F₁ - F₂‖₁ * exp(‖F₁‖₁ + ‖F₂‖₁ + 1)`.
3. **Unconditional Infinite-Dimensional Fredholm Determinant `fredholmDet`:**
   - `fredholmDet (K : traceClassIdeal H) : ℂ` as the Cauchy limit of `finRankDetOneAdd`
     along finite-rank projections, proved basis-independent via
     `tendsto_finRankDetOneAdd_of_tendsto_traceNorm`.
   - `fredholmDet_zero`, `fredholmDet_eq_finRankDetOneAdd`, `fredholmDet_mul`,
     `fredholmDet_sylvester_hs`, `fredholmDet_sylvester`, `fredholmDet_ne_zero_iff_isUnit`
     (via Feshbach finite-rank reduction), and `relativeFredholmDet` cocycle multiplicativity
     bridging to `RelativeFredholmDeterminant.relative_det_mul`.
-/

namespace InfoGeometry.Analysis.FredholmDeterminantTraceClass

open scoped ComplexOrder ComplexConjugate NNReal Matrix InnerProductSpace
open Complex
open InfoGeometry.Analysis.HilbertSpaceSchattenIdeals
open InfoGeometry.Analysis.RelativeFredholmDeterminant

section FiniteRank

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A bounded operator `F : H →L[ℂ] H` has **finite rank** if its range is finite-dimensional. -/
def IsFiniteRank (F : H →L[ℂ] H) : Prop :=
  FiniteDimensional ℂ (LinearMap.range F.toLinearMap)

theorem isFiniteRank_iff_exists_finset_rankOne (F : H →L[ℂ] H) :
    IsFiniteRank F ↔
      ∃ (n : ℕ) (u v : Fin n → H), F = ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i) := by
  constructor
  · intro hfin
    let V : Submodule ℂ H := LinearMap.range F.toLinearMap
    let : FiniteDimensional ℂ V := hfin
    let b := stdOrthonormalBasis ℂ V
    refine ⟨Module.finrank ℂ V, fun i => (b i : H),
      fun i => ContinuousLinearMap.adjoint F (b i), ?_⟩
    ext x
    have hmem : F x ∈ V := LinearMap.mem_range_self _ x
    have hrepr := b.sum_repr' ⟨F x, hmem⟩
    have hval : F x = ∑ i, ⟪(b i : H), F x⟫_ℂ • (b i : H) := by
      have hc := congrArg Subtype.val hrepr
      simpa [Submodule.coe_sum, Submodule.coe_smul] using hc.symm
    rw [hval, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  · rintro ⟨n, u, v, rfl⟩
    unfold IsFiniteRank
    have hle :
        LinearMap.range (∑ i : Fin n, InnerProductSpace.rankOne ℂ (u i) (v i)).toLinearMap ≤
          Submodule.span ℂ (Set.range u) := by
      rintro y ⟨x, hxy⟩
      rw [← hxy]
      change (∑ i : Fin n, InnerProductSpace.rankOne ℂ (u i) (v i)) x ∈
        Submodule.span ℂ (Set.range u)
      rw [sum_apply]
      exact Submodule.sum_mem _ fun i _ => by
        rw [InnerProductSpace.rankOne_apply]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
    exact Submodule.finiteDimensional_of_le hle

omit [CompleteSpace H] in
theorem isFiniteRank_zero : IsFiniteRank (0 : H →L[ℂ] H) := by
  unfold IsFiniteRank
  have hbot : LinearMap.range (0 : H →L[ℂ] H).toLinearMap = ⊥ := by
    ext x; simp
  rw [hbot]
  infer_instance

theorem isFiniteRank_rankOne (u v : H) : IsFiniteRank (InnerProductSpace.rankOne ℂ u v) := by
  rw [isFiniteRank_iff_exists_finset_rankOne]
  refine ⟨1, fun _ => u, fun _ => v, ?_⟩
  simp

omit [CompleteSpace H] in
theorem isFiniteRank_add {F₁ F₂ : H →L[ℂ] H}
    (h1 : IsFiniteRank F₁) (h2 : IsFiniteRank F₂) : IsFiniteRank (F₁ + F₂) := by
  unfold IsFiniteRank at *
  have hle : LinearMap.range (F₁ + F₂).toLinearMap ≤
      LinearMap.range F₁.toLinearMap ⊔ LinearMap.range F₂.toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (LinearMap.mem_range_self _ x))
      (Submodule.mem_sup_right (LinearMap.mem_range_self _ x))
  have : FiniteDimensional ℂ (LinearMap.range F₁.toLinearMap) := h1
  have : FiniteDimensional ℂ (LinearMap.range F₂.toLinearMap) := h2
  exact Submodule.finiteDimensional_of_le hle

omit [CompleteSpace H] in
theorem isFiniteRank_neg {F : H →L[ℂ] H} (hF : IsFiniteRank F) : IsFiniteRank (-F) := by
  unfold IsFiniteRank at *
  have hle : LinearMap.range (-F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact Submodule.neg_mem _ (LinearMap.mem_range_self _ x)
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  exact Submodule.finiteDimensional_of_le hle

omit [CompleteSpace H] in
theorem isFiniteRank_sub {F₁ F₂ : H →L[ℂ] H}
    (h1 : IsFiniteRank F₁) (h2 : IsFiniteRank F₂) : IsFiniteRank (F₁ - F₂) := by
  rw [sub_eq_add_neg]
  exact isFiniteRank_add h1 (isFiniteRank_neg h2)

omit [CompleteSpace H] in
theorem isFiniteRank_smul (c : ℂ) {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    IsFiniteRank (c • F) := by
  unfold IsFiniteRank at *
  have hle : LinearMap.range (c • F).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact Submodule.smul_mem _ c (LinearMap.mem_range_self _ x)
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  exact Submodule.finiteDimensional_of_le hle

omit [CompleteSpace H] in
theorem isFiniteRank_mul_left (A : H →L[ℂ] H) {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    IsFiniteRank (A * F) := by
  unfold IsFiniteRank at *
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  change FiniteDimensional ℂ (LinearMap.range (A.toLinearMap ∘ₗ F.toLinearMap))
  rw [LinearMap.range_comp]
  exact Module.Finite.map (LinearMap.range F.toLinearMap) A.toLinearMap

omit [CompleteSpace H] in
theorem isFiniteRank_mul_right {F : H →L[ℂ] H} (A : H →L[ℂ] H) (hF : IsFiniteRank F) :
    IsFiniteRank (F * A) := by
  unfold IsFiniteRank at *
  have : FiniteDimensional ℂ (LinearMap.range F.toLinearMap) := hF
  have hle : LinearMap.range (F * A).toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro y ⟨x, rfl⟩
    exact LinearMap.mem_range_self _ (A x)
  exact Submodule.finiteDimensional_of_le hle

theorem isFiniteRank_adjoint {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    IsFiniteRank (ContinuousLinearMap.adjoint F) := by
  rcases (isFiniteRank_iff_exists_finset_rankOne F).mp hF with ⟨n, u, v, rfl⟩
  rw [isFiniteRank_iff_exists_finset_rankOne]
  refine ⟨n, v, u, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x
  refine ext_inner_left ℂ fun y => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, InnerProductSpace.rankOne_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm, mul_comm]

theorem isFiniteRank_mem_traceClassIdeal {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    F ∈ traceClassIdeal H := by
  rcases (isFiniteRank_iff_exists_finset_rankOne F).mp hF with ⟨n, u, v, rfl⟩
  exact (traceClassIdeal H).sum_mem fun i _ => rankOne_mem_traceClass (u i) (v i)

end FiniteRank

section TraceNorm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Trace norm `‖K‖₁ := ‖√|K|‖₂²` (`= Tr(|K|)` for `K ∈ S₁`). -/
noncomputable def traceNorm (K : H →L[ℂ] H) : ℝ :=
  hsNormSq (sqrtAbsOp K)

theorem traceNorm_nonneg (K : H →L[ℂ] H) : 0 ≤ traceNorm K :=
  hsNormSq_nonneg _

@[simp]
theorem traceNorm_zero : traceNorm (0 : H →L[ℂ] H) = 0 := by
  unfold traceNorm sqrtAbsOp absOp
  simp

theorem traceNorm_eq_re_opTrace_absOp {K : H →L[ℂ] H} (_ : K ∈ traceClassIdeal H) :
    traceNorm K = (opTrace (absOp K)).re := by
  unfold traceNorm
  have heq : absOp K = ContinuousLinearMap.adjoint (sqrtAbsOp K) * sqrtAbsOp K := by
    change absOp K = star (sqrtAbsOp K) * sqrtAbsOp K
    rw [(sqrtAbsOp_isSelfAdjoint K).star_eq, sqrtAbsOp_mul_self]
  rw [heq, opTrace_mul_hs_eq_hsInner, ContinuousLinearMap.adjoint_adjoint, hsInner_self]
  simp

/-- Master trace-norm duality bound: `‖Tr(V * K)‖ ≤ ‖V‖ * ‖K‖₁` for all bounded `V` and `K ∈ S₁`. -/
theorem norm_opTrace_mul_le (V : H →L[ℂ] H) {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    ‖opTrace (V * K)‖ ≤ ‖V‖ * traceNorm K := by
  have hS : IsHilbertSchmidt (sqrtAbsOp K) := (mem_traceClassIdeal_iff_sqrt_absOp_hs K).mp hK
  have hfac : V * K = (V * polarPartialIsometry K * sqrtAbsOp K) * sqrtAbsOp K := by
    rw [mul_assoc, mul_assoc, sqrtAbsOp_mul_self, polarPartialIsometry_mul_absOp]
  rw [hfac, opTrace_mul_hs_eq_hsInner]
  have hU : IsHilbertSchmidt (V * polarPartialIsometry K * sqrtAbsOp K) :=
    isHilbertSchmidt_mul_left _ hS
  have hcs := norm_hsInner_le hU.adjoint hS
  rw [hsNorm_adjoint] at hcs
  have hnorm_U :
      hsNorm (V * polarPartialIsometry K * sqrtAbsOp K) ≤ ‖V‖ * hsNorm (sqrtAbsOp K) := by
    calc hsNorm ((V * polarPartialIsometry K) * sqrtAbsOp K)
        ≤ ‖V * polarPartialIsometry K‖ * hsNorm (sqrtAbsOp K) :=
          hsNorm_mul_left_le _ hS
      _ ≤ (‖V‖ * ‖polarPartialIsometry K‖) * hsNorm (sqrtAbsOp K) :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (hsNorm_nonneg _)
      _ ≤ (‖V‖ * 1) * hsNorm (sqrtAbsOp K) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (norm_polarPartialIsometry_le_one K) (norm_nonneg V))
            (hsNorm_nonneg _)
      _ = ‖V‖ * hsNorm (sqrtAbsOp K) := by rw [mul_one]
  calc ‖hsInner (ContinuousLinearMap.adjoint (V * polarPartialIsometry K * sqrtAbsOp K))
          (sqrtAbsOp K)‖
      ≤ hsNorm (V * polarPartialIsometry K * sqrtAbsOp K) * hsNorm (sqrtAbsOp K) := hcs
    _ ≤ (‖V‖ * hsNorm (sqrtAbsOp K)) * hsNorm (sqrtAbsOp K) :=
          mul_le_mul_of_nonneg_right hnorm_U (hsNorm_nonneg _)
    _ = ‖V‖ * hsNorm (sqrtAbsOp K) ^ 2 := by ring
    _ = ‖V‖ * traceNorm K := by rw [hsNorm_sq]; rfl

theorem norm_opTrace_le_traceNorm {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    ‖opTrace K‖ ≤ traceNorm K := by
  have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  have h := norm_opTrace_mul_le (1 : H →L[ℂ] H) hK
  rw [one_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_right h1 (traceNorm_nonneg K)).trans_eq (one_mul _))

theorem traceNorm_add_le {K₁ K₂ : H →L[ℂ] H}
    (h1 : K₁ ∈ traceClassIdeal H) (h2 : K₂ ∈ traceClassIdeal H) :
    traceNorm (K₁ + K₂) ≤ traceNorm K₁ + traceNorm K₂ := by
  let U := ContinuousLinearMap.adjoint (polarPartialIsometry (K₁ + K₂))
  have hU : ‖U‖ ≤ 1 := by
    dsimp [U]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_polarPartialIsometry_le_one _
  rw [traceNorm_eq_re_opTrace_absOp ((traceClassIdeal H).add_mem h1 h2),
    ← polarPartialIsometry_adjoint_mul_self (K₁ + K₂)]
  change (opTrace (U * (K₁ + K₂))).re ≤ traceNorm K₁ + traceNorm K₂
  rw [mul_add, opTrace_add (mul_left_mem_traceClassIdeal U h1) (mul_left_mem_traceClassIdeal U h2),
    Complex.add_re]
  have hb1 : (opTrace (U * K₁)).re ≤ traceNorm K₁ :=
    (Complex.re_le_norm _).trans ((norm_opTrace_mul_le U h1).trans
      (mul_le_of_le_one_left (traceNorm_nonneg K₁) hU))
  have hb2 : (opTrace (U * K₂)).re ≤ traceNorm K₂ :=
    (Complex.re_le_norm _).trans ((norm_opTrace_mul_le U h2).trans
      (mul_le_of_le_one_left (traceNorm_nonneg K₂) hU))
  exact add_le_add hb1 hb2

theorem traceNorm_neg (K : H →L[ℂ] H) : traceNorm (-K) = traceNorm K := by
  unfold traceNorm sqrtAbsOp absOp
  simp

theorem traceNorm_sub_le {K₁ K₂ : H →L[ℂ] H}
    (h1 : K₁ ∈ traceClassIdeal H) (h2 : K₂ ∈ traceClassIdeal H) :
    traceNorm (K₁ - K₂) ≤ traceNorm K₁ + traceNorm K₂ := by
  rw [sub_eq_add_neg]
  exact (traceNorm_add_le h1 ((traceClassIdeal H).neg_mem h2)).trans_eq (by rw [traceNorm_neg])

theorem traceNorm_mul_left_le (A : H →L[ℂ] H) {K : H →L[ℂ] H}
    (hK : K ∈ traceClassIdeal H) :
    traceNorm (A * K) ≤ ‖A‖ * traceNorm K := by
  let U := ContinuousLinearMap.adjoint (polarPartialIsometry (A * K))
  have hU : ‖U‖ ≤ 1 := by
    dsimp [U]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_polarPartialIsometry_le_one _
  rw [traceNorm_eq_re_opTrace_absOp (mul_left_mem_traceClassIdeal A hK),
    ← polarPartialIsometry_adjoint_mul_self (A * K)]
  change (opTrace (U * (A * K))).re ≤ ‖A‖ * traceNorm K
  rw [← mul_assoc]
  calc (opTrace ((U * A) * K)).re
      ≤ ‖opTrace ((U * A) * K)‖ := Complex.re_le_norm _
    _ ≤ ‖U * A‖ * traceNorm K := norm_opTrace_mul_le (U * A) hK
    _ ≤ (‖U‖ * ‖A‖) * traceNorm K :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (traceNorm_nonneg K)
    _ ≤ (1 * ‖A‖) * traceNorm K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hU (norm_nonneg A))
          (traceNorm_nonneg K)
    _ = ‖A‖ * traceNorm K := by rw [one_mul]

theorem traceNorm_mul_right_le {K : H →L[ℂ] H} (A : H →L[ℂ] H)
    (hK : K ∈ traceClassIdeal H) :
    traceNorm (K * A) ≤ traceNorm K * ‖A‖ := by
  let U := ContinuousLinearMap.adjoint (polarPartialIsometry (K * A))
  have hU : ‖U‖ ≤ 1 := by
    dsimp [U]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_polarPartialIsometry_le_one _
  rw [traceNorm_eq_re_opTrace_absOp (mul_right_mem_traceClassIdeal A hK),
    ← polarPartialIsometry_adjoint_mul_self (K * A)]
  change (opTrace (U * (K * A))).re ≤ traceNorm K * ‖A‖
  rw [← mul_assoc, ← opTrace_mul_comm_bounded A (mul_left_mem_traceClassIdeal U hK), ← mul_assoc]
  calc (opTrace ((A * U) * K)).re
      ≤ ‖opTrace ((A * U) * K)‖ := Complex.re_le_norm _
    _ ≤ ‖A * U‖ * traceNorm K := norm_opTrace_mul_le (A * U) hK
    _ ≤ (‖A‖ * ‖U‖) * traceNorm K :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (traceNorm_nonneg K)
    _ ≤ (‖A‖ * 1) * traceNorm K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (norm_nonneg A))
          (traceNorm_nonneg K)
    _ = traceNorm K * ‖A‖ := by ring

theorem traceNorm_smul (c : ℂ) {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    traceNorm (c • K) = ‖c‖ * traceNorm K := by
  have hle : ∀ (d : ℂ) {T : H →L[ℂ] H}, T ∈ traceClassIdeal H →
      traceNorm (d • T) ≤ ‖d‖ * traceNorm T := by
    intro d T hT
    have heq : d • T = (d • (1 : H →L[ℂ] H)) * T := by ext x; simp
    rw [heq]
    refine (traceNorm_mul_left_le (d • (1 : H →L[ℂ] H)) hT).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (traceNorm_nonneg T)
    rw [norm_smul]
    have h1 : ‖(1 : H →L[ℂ] H)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
    exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg d)).trans_eq (mul_one _)
  by_cases hc : c = 0
  · subst hc; simp
  · refine le_antisymm (hle c hK) ?_
    have hrev := hle c⁻¹ (smul_mem_traceClassIdeal c hK)
    rw [inv_smul_smul₀ hc, norm_inv, mul_comm] at hrev
    exact (mul_comm _ _).trans_le ((le_mul_inv_iff₀ (norm_pos_iff.mpr hc)).mp hrev)

theorem traceNorm_adjoint {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    traceNorm (ContinuousLinearMap.adjoint K) = traceNorm K := by
  have hle : ∀ {T : H →L[ℂ] H}, T ∈ traceClassIdeal H →
      traceNorm (ContinuousLinearMap.adjoint T) ≤ traceNorm T := by
    intro T hT
    let U := ContinuousLinearMap.adjoint (polarPartialIsometry (ContinuousLinearMap.adjoint T))
    have hU : ‖U‖ ≤ 1 := by
      dsimp [U]
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact norm_polarPartialIsometry_le_one _
    rw [traceNorm_eq_re_opTrace_absOp (adjoint_mem_traceClassIdeal hT),
      ← polarPartialIsometry_adjoint_mul_self (ContinuousLinearMap.adjoint T)]
    change (opTrace (U * ContinuousLinearMap.adjoint T)).re ≤ traceNorm T
    have hadj : U * ContinuousLinearMap.adjoint T =
        ContinuousLinearMap.adjoint (T * ContinuousLinearMap.adjoint U) := by
      change U ∘L ContinuousLinearMap.adjoint T =
        ContinuousLinearMap.adjoint (T ∘L ContinuousLinearMap.adjoint U)
      rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    rw [hadj, opTrace_adjoint, Complex.conj_re,
      ← opTrace_mul_comm_bounded (ContinuousLinearMap.adjoint U) hT]
    calc (opTrace (ContinuousLinearMap.adjoint U * T)).re
        ≤ ‖opTrace (ContinuousLinearMap.adjoint U * T)‖ := Complex.re_le_norm _
      _ ≤ ‖ContinuousLinearMap.adjoint U‖ * traceNorm T :=
          norm_opTrace_mul_le (ContinuousLinearMap.adjoint U) hT
      _ = ‖U‖ * traceNorm T := by rw [ContinuousLinearMap.adjoint.norm_map]
      _ ≤ 1 * traceNorm T := mul_le_mul_of_nonneg_right hU (traceNorm_nonneg T)
      _ = traceNorm T := one_mul _
  refine le_antisymm (hle hK) ?_
  simpa [ContinuousLinearMap.adjoint_adjoint] using hle (adjoint_mem_traceClassIdeal hK)

theorem traceNorm_mul_hs_le {U V : H →L[ℂ] H}
    (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    traceNorm (U * V) ≤ hsNorm U * hsNorm V := by
  let W := ContinuousLinearMap.adjoint (polarPartialIsometry (U * V))
  have hW : ‖W‖ ≤ 1 := by
    dsimp [W]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact norm_polarPartialIsometry_le_one _
  rw [traceNorm_eq_re_opTrace_absOp (mul_mem_traceClassIdeal_of_hs hU hV),
    ← polarPartialIsometry_adjoint_mul_self (U * V)]
  change (opTrace (W * (U * V))).re ≤ hsNorm U * hsNorm V
  rw [← mul_assoc, opTrace_mul_hs_eq_hsInner]
  have hWU : IsHilbertSchmidt (W * U) := isHilbertSchmidt_mul_left W hU
  calc (hsInner (ContinuousLinearMap.adjoint (W * U)) V).re
      ≤ ‖hsInner (ContinuousLinearMap.adjoint (W * U)) V‖ := Complex.re_le_norm _
    _ ≤ hsNorm (ContinuousLinearMap.adjoint (W * U)) * hsNorm V := norm_hsInner_le hWU.adjoint hV
    _ = hsNorm (W * U) * hsNorm V := by rw [hsNorm_adjoint]
    _ ≤ (‖W‖ * hsNorm U) * hsNorm V :=
        mul_le_mul_of_nonneg_right (hsNorm_mul_left_le W hU) (hsNorm_nonneg V)
    _ ≤ (1 * hsNorm U) * hsNorm V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW (hsNorm_nonneg U))
          (hsNorm_nonneg V)
    _ = hsNorm U * hsNorm V := by rw [one_mul]

theorem opNorm_le_traceNorm {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    ‖K‖ ≤ traceNorm K := by
  refine ContinuousLinearMap.opNorm_le_bound K (traceNorm_nonneg K) fun x => ?_
  by_cases hKx : K x = 0
  · rw [hKx, norm_zero]
    exact mul_nonneg (traceNorm_nonneg K) (norm_nonneg x)
  · have hx0 : x ≠ 0 := fun h => hKx (by simp [h])
    let u : H := (‖x‖⁻¹ : ℂ) • x
    let v : H := (‖K x‖⁻¹ : ℂ) • K x
    have hrank : ‖InnerProductSpace.rankOne ℂ u v‖ ≤ 1 := by
      rw [InnerProductSpace.norm_rankOne]
      have hu : ‖u‖ = 1 := by
        simp [u, norm_smul, norm_ne_zero_iff.mpr hx0]
      have hv : ‖v‖ = 1 := by
        simp [v, norm_smul, norm_ne_zero_iff.mpr hKx]
      rw [hu, hv, mul_one]
    have htr : opTrace (InnerProductSpace.rankOne ℂ u v * K) =
        ((‖x‖⁻¹ * ‖K x‖ : ℝ) : ℂ) := by
      have heq : InnerProductSpace.rankOne ℂ u v * K =
          InnerProductSpace.rankOne ℂ u (ContinuousLinearMap.adjoint K v) := by
        ext y
        simp [mul_apply_eq_comp, InnerProductSpace.rankOne_apply,
          ContinuousLinearMap.adjoint_inner_left]
      rw [heq, opTrace_rankOne, ContinuousLinearMap.adjoint_inner_left]
      have hKxx : ⟪K x, K x⟫_ℂ = ((‖K x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_self_ofReal_re (𝕜 := ℂ) (K x), ← norm_sq_eq_re_inner (𝕜 := ℂ) (K x)]
        rfl
      dsimp only [u, v]
      rw [inner_smul_left, ContinuousLinearMap.map_smul, inner_smul_right, hKxx,
        map_inv₀, Complex.conj_ofReal]
      have hnx : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx0)
      have hnKx : (‖K x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hKx)
      rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hnx, hnKx]
    have hle := norm_opTrace_mul_le (InnerProductSpace.rankOne ℂ u v) hK
    rw [htr] at hle
    have hnorm_val : ‖((‖x‖⁻¹ * ‖K x‖ : ℝ) : ℂ)‖ = ‖x‖⁻¹ * ‖K x‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg x))
        (norm_nonneg (K x)))]
    rw [hnorm_val] at hle
    have hle1 : ‖x‖⁻¹ * ‖K x‖ ≤ traceNorm K :=
      hle.trans ((mul_le_mul_of_nonneg_right hrank (traceNorm_nonneg K)).trans_eq (one_mul _))
    exact (inv_mul_le_iff₀ (norm_pos_iff.mpr hx0)).mp hle1 |>.trans_eq (mul_comm _ _)

theorem traceNorm_eq_zero_iff {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    traceNorm K = 0 ↔ K = 0 := by
  constructor
  · intro h
    have hle := opNorm_le_traceNorm hK
    rw [h] at hle
    exact norm_le_zero_iff.mp hle
  · rintro rfl
    exact traceNorm_zero

theorem traceNorm_rankOne (u v : H) :
    traceNorm (InnerProductSpace.rankOne ℂ u v) = ‖u‖ * ‖v‖ := by
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  have hle : traceNorm (InnerProductSpace.rankOne ℂ u v) ≤ ‖u‖ * ‖v‖ := by
    let w : H := (‖v‖⁻¹ : ℂ) • v
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hw : ⟪w, w⟫_ℂ = 1 := by
      rw [← inner_self_ofReal_re (𝕜 := ℂ) w, ← norm_sq_eq_re_inner (𝕜 := ℂ) w,
        hw_norm, one_pow]
      simp
    have hfac : InnerProductSpace.rankOne ℂ u v =
        InnerProductSpace.rankOne ℂ u w * InnerProductSpace.rankOne ℂ w v := by
      ext x
      simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply]
      rw [inner_smul_right, hw, mul_one]
    rw [hfac]
    refine (traceNorm_mul_hs_le (rankOne_mem_hs u w) (rankOne_mem_hs w v)).trans ?_
    have h1 : hsNorm (InnerProductSpace.rankOne ℂ u w) = ‖u‖ := by
      rw [← Real.sqrt_sq (norm_nonneg u)]
      unfold hsNorm
      congr 1
      rw [hsNormSq_eq_tsum (canonBasis H)]
      have hparse := (canonBasis H).hasSum_inner_mul_inner w w
      have hsum_w : HasSum (fun i => ‖⟪w, canonBasis H i⟫_ℂ‖ ^ 2) 1 := by
        convert Complex.reCLM.hasSum hparse using 1
        · ext i
          rw [Complex.reCLM_apply, mul_comm, ← inner_conj_symm (canonBasis H i) w,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · rw [Complex.reCLM_apply, hw]; simp
      have heq : (fun i => ‖InnerProductSpace.rankOne ℂ u w (canonBasis H i)‖ ^ 2) =
          fun i => ‖u‖ ^ 2 * ‖⟪w, canonBasis H i⟫_ℂ‖ ^ 2 := by
        ext i; simp [InnerProductSpace.rankOne_apply, norm_smul, mul_pow, mul_comm]
      rw [heq, tsum_mul_left, hsum_w.tsum_eq, mul_one]
    have h2 : hsNorm (InnerProductSpace.rankOne ℂ w v) = ‖v‖ := by
      rw [← Real.sqrt_sq (norm_nonneg v)]
      unfold hsNorm
      congr 1
      rw [hsNormSq_eq_tsum (canonBasis H)]
      have hparse := (canonBasis H).hasSum_inner_mul_inner v v
      have hsum_v : HasSum (fun i => ‖⟪v, canonBasis H i⟫_ℂ‖ ^ 2) (‖v‖ ^ 2) := by
        convert Complex.reCLM.hasSum hparse using 1
        · ext i
          rw [Complex.reCLM_apply, mul_comm, ← inner_conj_symm (canonBasis H i) v,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · rw [Complex.reCLM_apply, norm_sq_eq_re_inner (𝕜 := ℂ) v]; rfl
      have heq : (fun i => ‖InnerProductSpace.rankOne ℂ w v (canonBasis H i)‖ ^ 2) =
          fun i => ‖⟪v, canonBasis H i⟫_ℂ‖ ^ 2 := by
        ext i; simp [InnerProductSpace.rankOne_apply, norm_smul, hw_norm]
      rw [heq, hsum_v.tsum_eq]
    rw [h1, h2]
  have hge : ‖u‖ * ‖v‖ ≤ traceNorm (InnerProductSpace.rankOne ℂ u v) := by
    let V := InnerProductSpace.rankOne ℂ ((‖v‖⁻¹ : ℂ) • v) ((‖u‖⁻¹ : ℂ) • u)
    have hV : ‖V‖ ≤ 1 := by
      rw [InnerProductSpace.norm_rankOne]
      simp [norm_smul, norm_ne_zero_iff.mpr hu, norm_ne_zero_iff.mpr hv]
    have hu_inner : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_ofReal_re (𝕜 := ℂ) u, ← norm_sq_eq_re_inner (𝕜 := ℂ) u]
      rfl
    have hv_inner : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_self_ofReal_re (𝕜 := ℂ) v, ← norm_sq_eq_re_inner (𝕜 := ℂ) v]
      rfl
    have hmul : V * InnerProductSpace.rankOne ℂ u v =
        InnerProductSpace.rankOne ℂ ((‖v‖⁻¹ : ℂ) • v) ((‖u‖ : ℂ) • v) := by
      ext x
      simp only [V, mul_apply_eq_comp, InnerProductSpace.rankOne_apply]
      have h1 : ⟪(‖u‖⁻¹ : ℂ) • u, u⟫_ℂ = (‖u‖ : ℂ) := by
        rw [inner_smul_left, hu_inner, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)]
      rw [inner_smul_right, h1, inner_smul_left, Complex.conj_ofReal, smul_smul, smul_smul]
      congr 1
      ring
    have htr : opTrace (V * InnerProductSpace.rankOne ℂ u v) = ((‖u‖ * ‖v‖ : ℝ) : ℂ) := by
      rw [hmul, opTrace_rankOne]
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal,
        hv_inner, Complex.ofReal_mul, Complex.ofReal_pow]
      have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      field_simp [hnv]
    have hbd := norm_opTrace_mul_le V (rankOne_mem_traceClass u v)
    rw [htr] at hbd
    have hnorm_val : ‖((‖u‖ * ‖v‖ : ℝ) : ℂ)‖ = ‖u‖ * ‖v‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    rw [hnorm_val] at hbd
    exact hbd.trans ((mul_le_mul_of_nonneg_right hV (traceNorm_nonneg _)).trans_eq (one_mul _))
  exact le_antisymm hle hge

end TraceNorm

section FiniteRankApproximation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-rank orthogonal projection onto `span {b i | i ∈ s}` for a Hilbert basis `b`. -/
noncomputable def projFinset {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i) (b i)

theorem projFinset_isFiniteRank {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsFiniteRank (projFinset b s) := by
  classical
  unfold projFinset
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteRank_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isFiniteRank_add (isFiniteRank_rankOne _ _) ih

omit [CompleteSpace H] in
theorem projFinset_apply_basis {ι : Type*} [DecidableEq ι]
    (b : HilbertBasis ι ℂ H) (s : Finset ι) (j : ι) :
    projFinset b s (b j) = if j ∈ s then b j else 0 := by
  unfold projFinset
  rw [sum_apply]
  have hterm : ∀ i ∈ s,
      InnerProductSpace.rankOne ℂ (b i) (b i) (b j) = if i = j then b j else 0 := by
    intro i _
    rw [InnerProductSpace.rankOne_apply, orthonormal_iff_ite.mp b.orthonormal]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']

theorem projFinset_isSelfAdjoint {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsSelfAdjoint (projFinset b s) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪projFinset b s x, y⟫_ℂ = ⟪x, projFinset b s y⟫_ℂ
  unfold projFinset
  simp only [sum_apply, sum_inner, inner_sum,
    InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← inner_conj_symm x (b i), mul_comm]

omit [CompleteSpace H] in
theorem projFinset_idem {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    projFinset b s * projFinset b s = projFinset b s := by
  classical
  ext x
  refine ext_inner_left ℂ fun y => ?_
  unfold projFinset
  simp only [mul_apply_eq_comp, sum_apply, inner_sum,
    InnerProductSpace.rankOne_apply, inner_smul_right]
  have heq : ∀ i ∈ s, (∑ j ∈ s, ⟪b j, x⟫_ℂ * ⟪b i, b j⟫_ℂ) * ⟪y, b i⟫_ℂ =
      ⟪b i, x⟫_ℂ * ⟪y, b i⟫_ℂ := by
    intro i hi
    have hsum : (∑ j ∈ s, ⟪b j, x⟫_ℂ * ⟪b i, b j⟫_ℂ) = ⟪b i, x⟫_ℂ := by
      have hterm : ∀ j ∈ s, ⟪b j, x⟫_ℂ * ⟪b i, b j⟫_ℂ =
          if j = i then ⟪b i, x⟫_ℂ else 0 := by
        intro j _
        rw [orthonormal_iff_ite.mp b.orthonormal, eq_comm (a := i) (b := j)]
        split_ifs with h
        · subst h; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hi]
    rw [hsum]
  exact Finset.sum_congr rfl heq

theorem norm_projFinset_le_one {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ‖projFinset b s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have hsq : ‖projFinset b s x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hp : ‖projFinset b s x‖ ^ 2 = ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2 := by
      have hself : ⟪projFinset b s x, projFinset b s x⟫_ℂ =
          ⟪x, projFinset b s x⟫_ℂ := by
        calc ⟪projFinset b s x, projFinset b s x⟫_ℂ
            = ⟪x, ContinuousLinearMap.adjoint (projFinset b s) (projFinset b s x)⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
          _ = ⟪x, (projFinset b s * projFinset b s) x⟫_ℂ := by
              rw [(projFinset_isSelfAdjoint b s).adjoint_eq, mul_apply_eq_comp]
          _ = ⟪x, projFinset b s x⟫_ℂ := by rw [projFinset_idem]
      rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
      change (⟪projFinset b s x, projFinset b s x⟫_ℂ).re = ∑ i ∈ s, ‖⟪b i, x⟫_ℂ‖ ^ 2
      rw [hself]
      unfold projFinset
      simp only [sum_apply, inner_sum, InnerProductSpace.rankOne_apply,
        inner_smul_right, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← inner_conj_symm (b i) x, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re, norm_conj]
    have hparse : HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
      have hh := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hh
      have hnr : ‖b.repr x‖ = ‖x‖ := b.repr.norm_map x
      rw [hnr] at hh
      refine hh.congr_fun fun i => ?_
      rw [b.repr_apply_apply]
    rw [hp, ← hparse.tsum_eq]
    exact hparse.summable.sum_le_tsum s (fun _ _ => sq_nonneg _)
  exact le_of_sq_le_sq hsq (norm_nonneg x)

theorem norm_one_sub_projFinset_le_one {ι : Type*} (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    ‖(1 : H →L[ℂ] H) - projFinset b s‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  have horth : ⟪projFinset b s x, x - projFinset b s x⟫_ℂ = 0 := by
    have hself : ⟪projFinset b s x, projFinset b s x⟫_ℂ = ⟪projFinset b s x, x⟫_ℂ := by
      calc ⟪projFinset b s x, projFinset b s x⟫_ℂ
          = ⟪ContinuousLinearMap.adjoint (projFinset b s) (projFinset b s x), x⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
        _ = ⟪(projFinset b s * projFinset b s) x, x⟫_ℂ := by
            rw [(projFinset_isSelfAdjoint b s).adjoint_eq, mul_apply_eq_comp]
        _ = ⟪projFinset b s x, x⟫_ℂ := by rw [projFinset_idem]
    rw [inner_sub_right, hself, sub_self]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  have hsum : projFinset b s x + (x - projFinset b s x) = x := by abel
  rw [hsum] at hpyth
  have hle : ‖((1 : H →L[ℂ] H) - projFinset b s) x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    change ‖x - projFinset b s x‖ ^ 2 ≤ ‖x‖ ^ 2
    nlinarith [sq_nonneg ‖projFinset b s x‖]
  exact le_of_sq_le_sq hle (norm_nonneg x)

theorem tendsto_hsNorm_mul_one_sub_projFinset {ι : Type*} (b : HilbertBasis ι ℂ H)
    {U : H →L[ℂ] H} (hU : IsHilbertSchmidt U) :
    Filter.Tendsto (fun s : Finset ι => hsNorm (U * ((1 : H →L[ℂ] H) - projFinset b s)))
      Filter.atTop (nhds 0) := by
  classical
  have hsum := hU.summable b
  have hsq : Filter.Tendsto (fun s : Finset ι =>
      hsNormSq (U * ((1 : H →L[ℂ] H) - projFinset b s))) Filter.atTop (nhds 0) := by
    have htend : Filter.Tendsto
        (fun s : Finset ι => ∑' i, ‖U (b i)‖ ^ 2 - ∑ i ∈ s, ‖U (b i)‖ ^ 2)
        Filter.atTop (nhds 0) := by
      have h0 : ∑' i, ‖U (b i)‖ ^ 2 - ∑' i, ‖U (b i)‖ ^ 2 = 0 := sub_self _
      rw [← h0]
      exact tendsto_const_nhds.sub hsum.hasSum
    refine htend.congr fun s => ?_
    rw [hsNormSq_eq_tsum b]
    have heq : (fun i => ‖(U * ((1 : H →L[ℂ] H) - projFinset b s)) (b i)‖ ^ 2) =
        fun i => if i ∈ s then (0 : ℝ) else ‖U (b i)‖ ^ 2 := by
      ext i
      simp only [mul_apply_eq_comp, sub_apply, projFinset_apply_basis]
      split_ifs with h
      · simp
      · simp
    rw [heq]
    have hsplit := hsum.sum_add_tsum_compl (s := s)
    have hcompl : (∑' i : ↥(sᶜ : Set ι), ‖U (b i.1)‖ ^ 2) =
        ∑' i : ι, if i ∈ s then (0 : ℝ) else ‖U (b i)‖ ^ 2 := by
      have heq2 : (fun i : ι => if i ∈ s then (0 : ℝ) else ‖U (b i)‖ ^ 2) =
          Function.extend Subtype.val (fun i : ↥(sᶜ : Set ι) => ‖U (b i.1)‖ ^ 2) 0 := by
        ext i
        by_cases hi : i ∈ s
        · simp [hi, Function.extend_apply']
        · have hmem : i ∈ (sᶜ : Set ι) := hi
          rw [ite_eq_right_iff.mpr fun h => absurd h hi,
            ← Function.Injective.extend_apply Subtype.val_injective
              (fun j : ↥(sᶜ : Set ι) => ‖U (b j.1)‖ ^ 2) 0 ⟨i, hmem⟩]
      rw [heq2, tsum_extend_zero Subtype.val_injective]
    linarith [hsplit, hcompl]
  have hsqrt := hsq.sqrt
  simpa [hsNorm] using hsqrt

theorem tendsto_hsNorm_one_sub_projFinset_mul {ι : Type*} (b : HilbertBasis ι ℂ H)
    {U : H →L[ℂ] H} (hU : IsHilbertSchmidt U) :
    Filter.Tendsto (fun s : Finset ι => hsNorm (((1 : H →L[ℂ] H) - projFinset b s) * U))
      Filter.atTop (nhds 0) := by
  have heq : (fun s : Finset ι => hsNorm (((1 : H →L[ℂ] H) - projFinset b s) * U)) =
      fun s => hsNorm (ContinuousLinearMap.adjoint U * ((1 : H →L[ℂ] H) - projFinset b s)) := by
    ext s
    rw [← hsNorm_adjoint]
    change hsNorm (ContinuousLinearMap.adjoint (((1 : H →L[ℂ] H) - projFinset b s) ∘L U)) = _
    rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
      (projFinset_isSelfAdjoint b s).adjoint_eq]
    rfl
  rw [heq]
  exact tendsto_hsNorm_mul_one_sub_projFinset b hU.adjoint

/-- Finite-rank projection approximation in `traceNorm`: `P_s K P_s → K` in `‖·‖₁`. -/
theorem tendsto_traceNorm_projFinset {ι : Type*} (b : HilbertBasis ι ℂ H)
    {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    Filter.Tendsto (fun s : Finset ι => traceNorm (K - projFinset b s * K * projFinset b s))
      Filter.atTop (nhds 0) := by
  induction hK using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨U, V, hU, hV, rfl⟩
    have hbd : ∀ s : Finset ι,
        traceNorm (U * V - projFinset b s * (U * V) * projFinset b s) ≤
          hsNorm (((1 : H →L[ℂ] H) - projFinset b s) * U) * hsNorm V +
            hsNorm U * hsNorm (V * ((1 : H →L[ℂ] H) - projFinset b s)) := by
      intro s
      let P := projFinset b s
      let Q : H →L[ℂ] H := 1 - P
      have hid : U * V - P * (U * V) * P = (Q * U) * V + (P * U) * (V * Q) := by
        dsimp [Q, P]; noncomm_ring
      rw [hid]
      have h1 : (Q * U) * V ∈ traceClassIdeal H :=
        mul_mem_traceClassIdeal_of_hs (isHilbertSchmidt_mul_left Q hU) hV
      have h2 : (P * U) * (V * Q) ∈ traceClassIdeal H :=
        mul_mem_traceClassIdeal_of_hs (isHilbertSchmidt_mul_left P hU)
          (isHilbertSchmidt_mul_right Q hV)
      refine (traceNorm_add_le h1 h2).trans ?_
      refine add_le_add (traceNorm_mul_hs_le (isHilbertSchmidt_mul_left Q hU) hV) ?_
      refine (traceNorm_mul_hs_le (isHilbertSchmidt_mul_left P hU)
        (isHilbertSchmidt_mul_right Q hV)).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (hsNorm_nonneg _)
      exact (hsNorm_mul_left_le P hU).trans
        ((mul_le_mul_of_nonneg_right (norm_projFinset_le_one b s) (hsNorm_nonneg U)).trans_eq
          (one_mul _))
    have ht1 : Filter.Tendsto (fun s : Finset ι =>
        hsNorm (((1 : H →L[ℂ] H) - projFinset b s) * U) * hsNorm V +
          hsNorm U * hsNorm (V * ((1 : H →L[ℂ] H) - projFinset b s)))
        Filter.atTop (nhds (0 * hsNorm V + hsNorm U * 0)) :=
      ((tendsto_hsNorm_one_sub_projFinset_mul b hU).mul_const (hsNorm V)).add
        ((tendsto_hsNorm_mul_one_sub_projFinset b hV).const_mul (hsNorm U))
    rw [zero_mul, mul_zero, add_zero] at ht1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht1
      (fun _ => traceNorm_nonneg _) hbd
  | zero => simp
  | add x y hxm hym hx hy =>
    have hbd : ∀ s : Finset ι,
        traceNorm ((x + y) - projFinset b s * (x + y) * projFinset b s) ≤
          traceNorm (x - projFinset b s * x * projFinset b s) +
            traceNorm (y - projFinset b s * y * projFinset b s) := by
      intro s
      have hid : (x + y) - projFinset b s * (x + y) * projFinset b s =
          (x - projFinset b s * x * projFinset b s) +
            (y - projFinset b s * y * projFinset b s) := by noncomm_ring
      rw [hid]
      exact traceNorm_add_le
        ((traceClassIdeal H).sub_mem hxm
          (mul_right_mem_traceClassIdeal _ (mul_left_mem_traceClassIdeal _ hxm)))
        ((traceClassIdeal H).sub_mem hym
          (mul_right_mem_traceClassIdeal _ (mul_left_mem_traceClassIdeal _ hym)))
    have ht : Filter.Tendsto (fun s : Finset ι =>
        traceNorm (x - projFinset b s * x * projFinset b s) +
          traceNorm (y - projFinset b s * y * projFinset b s))
        Filter.atTop (nhds (0 + 0)) := hx.add hy
    rw [add_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => traceNorm_nonneg _) hbd
  | neg x _ hx =>
    refine hx.congr fun s => ?_
    have hid : -x - projFinset b s * (-x) * projFinset b s =
        -(x - projFinset b s * x * projFinset b s) := by noncomm_ring
    rw [hid, traceNorm_neg]

end FiniteRankApproximation

section FinRankDeterminant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
lemma range_one_add_invariant (F : H →L[ℂ] H) {V : Submodule ℂ H}
    (hV : LinearMap.range F.toLinearMap ≤ V) :
    V ≤ V.comap (1 + F.toLinearMap) := by
  intro x hx
  rw [Submodule.mem_comap, LinearMap.add_apply]
  change x + F x ∈ V
  exact V.add_mem hx (hV (LinearMap.mem_range_self _ x))

/-- Finite-rank Fredholm determinant `det(1 + F)` defined on `range F`. -/
noncomputable def finRankDetOneAdd (F : H →L[ℂ] H) : ℂ :=
  ((1 + F.toLinearMap).restrict (range_one_add_invariant F le_rfl)).det

omit [CompleteSpace H] in
/-- Independence of `finRankDetOneAdd F` from the choice of containing finite-dimensional
subspace `V ≥ range F`. -/
theorem finRankDetOneAdd_eq_det_on_submodule {F : H →L[ℂ] H}
    {V : Submodule ℂ H} [FiniteDimensional ℂ V]
    (hV : LinearMap.range F.toLinearMap ≤ V) :
    finRankDetOneAdd F = ((1 + F.toLinearMap).restrict (range_one_add_invariant F hV)).det := by
  let W₀ : Submodule ℂ H := LinearMap.range F.toLinearMap
  let W : Submodule ℂ V := W₀.comap V.subtype
  let e : V →ₗ[ℂ] V := (1 + F.toLinearMap).restrict (range_one_add_invariant F hV)
  have heW : W ≤ W.comap e := by
    rintro ⟨x, hx⟩ hmem
    change x + F x ∈ W₀
    exact W₀.add_mem hmem (LinearMap.mem_range_self _ x)
  have hsplit := LinearMap.det_eq_det_mul_det W e heW
  have hquot : (W.mapQ W e heW).det = 1 := by
    have hid : W.mapQ W e heW = LinearMap.id := by
      refine LinearMap.ext fun q => ?_
      rcases Submodule.Quotient.mk_surjective W q with ⟨⟨x, hx⟩, rfl⟩
      change W.mkQ (e ⟨x, hx⟩) = W.mkQ ⟨x, hx⟩
      apply (Submodule.Quotient.eq W).mpr
      change (x + F x) - x ∈ W₀
      rw [add_sub_cancel_left]
      exact LinearMap.mem_range_self _ x
    rw [hid, LinearMap.det_id]
  rw [hquot, mul_one] at hsplit
  let hcong : W ≃ₗ[ℂ] W₀ :=
    { toFun := fun ⟨⟨x, _⟩, hx⟩ => ⟨x, hx⟩
      invFun := fun ⟨x, hx⟩ => ⟨⟨x, hV hx⟩, hx⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hdet_eq : (e.restrict heW).det =
      ((1 + F.toLinearMap).restrict (range_one_add_invariant F le_rfl)).det := by
    rw [← LinearMap.det_conj _ hcong]
    congr 1
  exact hdet_eq.symm.trans hsplit.symm

theorem finRankDetOneAdd_eq_matrix_det {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H']
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ H') (F : H' →L[ℂ] H') :
    finRankDetOneAdd F = Matrix.det (1 + LinearMap.toMatrix b b F.toLinearMap) := by
  have htop := finRankDetOneAdd_eq_det_on_submodule (F := F) (V := ⊤) le_top
  rw [htop]
  let e : (⊤ : Submodule ℂ H') ≃ₗ[ℂ] H' := Submodule.topEquiv
  have hdet : ((1 + F.toLinearMap).restrict (range_one_add_invariant F le_top)).det =
      (1 + F.toLinearMap).det := by
    rw [← LinearMap.det_conj _ e]
    congr 1
  rw [hdet, ← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_one]

omit [CompleteSpace H] in
@[simp]
theorem finRankDetOneAdd_zero : finRankDetOneAdd (0 : H →L[ℂ] H) = 1 := by
  have h0 : finRankDetOneAdd (0 : H →L[ℂ] H) =
      ((1 + (0 : H →L[ℂ] H).toLinearMap).restrict (range_one_add_invariant 0 le_rfl)).det := rfl
  rw [h0]
  have hid : (1 + (0 : H →L[ℂ] H).toLinearMap).restrict (range_one_add_invariant 0 le_rfl) =
      LinearMap.id := by
    ext ⟨x, hx⟩; simp
  rw [hid, LinearMap.det_id]

omit [CompleteSpace H] in
theorem finRankDetOneAdd_mul {F₁ F₂ : H →L[ℂ] H}
    (h1 : IsFiniteRank F₁) (h2 : IsFiniteRank F₂) :
    finRankDetOneAdd (F₁ + F₂ + F₁ * F₂) = finRankDetOneAdd F₁ * finRankDetOneAdd F₂ := by
  let V : Submodule ℂ H := LinearMap.range F₁.toLinearMap ⊔ LinearMap.range F₂.toLinearMap
  have : FiniteDimensional ℂ F₁.toLinearMap.range := h1
  have : FiniteDimensional ℂ F₂.toLinearMap.range := h2
  have h1V : LinearMap.range F₁.toLinearMap ≤ V := le_sup_left
  have h2V : LinearMap.range F₂.toLinearMap ≤ V := le_sup_right
  have h12V : LinearMap.range (F₁ + F₂ + F₁ * F₂).toLinearMap ≤ V := by
    rintro y ⟨x, hxy⟩
    rw [← hxy]
    change (F₁ + F₂ + F₁ * F₂) x ∈ V
    simp only [add_apply, mul_apply_eq_comp]
    exact V.add_mem (V.add_mem (h1V (LinearMap.mem_range_self _ x))
      (h2V (LinearMap.mem_range_self _ x))) (h1V (LinearMap.mem_range_self _ (F₂ x)))
  rw [finRankDetOneAdd_eq_det_on_submodule h12V,
    finRankDetOneAdd_eq_det_on_submodule h1V,
    finRankDetOneAdd_eq_det_on_submodule h2V, ← LinearMap.det_comp]
  congr 1
  ext ⟨x, hx⟩
  change x + (F₁ x + F₂ x + F₁ (F₂ x)) =
    (x + F₂ x) + F₁ (x + F₂ x)
  rw [map_add]
  abel

/-- Finite-rank Sylvester / Weinstein–Aronszajn identity bridged directly to
`RelativeFredholmDeterminant.sylvester_det_eq`. -/
theorem finRankDetOneAdd_sylvester (A : H →L[ℂ] H) {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    finRankDetOneAdd (A * F) = finRankDetOneAdd (F * A) := by
  rcases (isFiniteRank_iff_exists_finset_rankOne F).mp hF with ⟨n, u, v, rfl⟩
  let W : Submodule ℂ H :=
    Submodule.span ℂ (Set.range u) ⊔ Submodule.span ℂ (Set.range (fun i => A (u i)))
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range u)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (fun i => A (u i)))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_u : ∀ i, u i ∈ W := fun i =>
    Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
  have hW_Au : ∀ i, A (u i) ∈ W := fun i =>
    Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)
  have hAF : LinearMap.range (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)).toLinearMap ≤
      W := by
    rintro y ⟨x, hxy⟩
    rw [← hxy]
    change (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) x ∈ W
    simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply, map_sum, map_smul]
    exact W.sum_mem fun i _ => W.smul_mem _ (hW_Au i)
  have hFA : LinearMap.range ((∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) * A).toLinearMap ≤
      W := by
    rintro y ⟨x, hxy⟩
    rw [← hxy]
    change ((∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) * A) x ∈ W
    simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply]
    exact W.sum_mem fun i _ => W.smul_mem _ (hW_u i)
  rw [finRankDetOneAdd_eq_det_on_submodule hAF, finRankDetOneAdd_eq_det_on_submodule hFA]
  let b := stdOrthonormalBasis ℂ W
  rw [← LinearMap.det_toMatrix b.toBasis, ← LinearMap.det_toMatrix b.toBasis]
  let U_A : Matrix (Fin (Module.finrank ℂ W)) (Fin n) ℂ :=
    Matrix.of fun j i => ⟪(b j : H), A (u i)⟫_ℂ
  let V_W : Matrix (Fin n) (Fin (Module.finrank ℂ W)) ℂ :=
    Matrix.of fun i k => ⟪v i, (b k : H)⟫_ℂ
  let U_0 : Matrix (Fin (Module.finrank ℂ W)) (Fin n) ℂ :=
    Matrix.of fun j i => ⟪(b j : H), u i⟫_ℂ
  let V_A : Matrix (Fin n) (Fin (Module.finrank ℂ W)) ℂ :=
    Matrix.of fun i k => ⟪v i, A (b k : H)⟫_ℂ
  have hM1 : LinearMap.toMatrix b.toBasis b.toBasis
      ((1 + (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)).toLinearMap).restrict
        (range_one_add_invariant _ hAF)) = 1 + U_A * V_W := by
    ext j k
    rw [Matrix.add_apply, Matrix.one_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply]
    change ⟪(b j : H), (b k : H) +
        (A * ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) (b k : H)⟫_ℂ =
      (if j = k then 1 else 0) + (U_A * V_W) j k
    simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply, map_sum, map_smul,
      inner_add_right, inner_sum, inner_smul_right, Matrix.mul_apply, U_A, V_W, Matrix.of_apply]
    rw [show ⟪(b j : H), (b k : H)⟫_ℂ = ⟪b j, b k⟫_ℂ from rfl,
      orthonormal_iff_ite.mp b.orthonormal]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hM2 : LinearMap.toMatrix b.toBasis b.toBasis
      ((1 + ((∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) * A).toLinearMap).restrict
        (range_one_add_invariant _ hFA)) = 1 + U_0 * V_A := by
    ext j k
    rw [Matrix.add_apply, Matrix.one_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply]
    change ⟪(b j : H), (b k : H) +
        ((∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) * A) (b k : H)⟫_ℂ =
      (if j = k then 1 else 0) + (U_0 * V_A) j k
    simp only [mul_apply_eq_comp, sum_apply, InnerProductSpace.rankOne_apply,
      inner_add_right, inner_sum, inner_smul_right, Matrix.mul_apply, U_0, V_A, Matrix.of_apply]
    rw [show ⟪(b j : H), (b k : H)⟫_ℂ = ⟪b j, b k⟫_ℂ from rfl,
      orthonormal_iff_ite.mp b.orthonormal]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hV_eq : V_W * U_A = V_A * U_0 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, V_W, U_A, V_A, U_0, Matrix.of_apply]
    have hL : ∑ k : Fin (Module.finrank ℂ W), ⟪v i₁, (b k : H)⟫_ℂ * ⟪(b k : H), A (u i₂)⟫_ℂ =
        ⟪v i₁, A (u i₂)⟫_ℂ := by
      have hrepr := b.sum_repr' ⟨A (u i₂), hW_Au i₂⟩
      have hcoe : A (u i₂) = ∑ k, ⟪(b k : H), A (u i₂)⟫_ℂ • (b k : H) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hrepr).symm
      conv_rhs => rw [hcoe, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right, mul_comm]
    have hR : ∑ k : Fin (Module.finrank ℂ W), ⟪v i₁, A (b k : H)⟫_ℂ * ⟪(b k : H), u i₂⟫_ℂ =
        ⟪v i₁, A (u i₂)⟫_ℂ := by
      have hrepr := b.sum_repr' ⟨u i₂, hW_u i₂⟩
      have hcoe : u i₂ = ∑ k, ⟪(b k : H), u i₂⟫_ℂ • (b k : H) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hrepr).symm
      conv_rhs => rw [hcoe, map_sum, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, inner_smul_right, mul_comm]
    exact hL.trans hR.symm
  rw [hM1, hM2, sylvester_det_eq U_A V_W, hV_eq, ← sylvester_det_eq U_0 V_A]

omit [CompleteSpace H] in
/-- Finite-rank invertibility criterion: `finRankDetOneAdd F ≠ 0 ↔ IsUnit (1 + F)`. -/
theorem finRankDetOneAdd_ne_zero_iff_isUnit {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    finRankDetOneAdd F ≠ 0 ↔ IsUnit ((1 : H →L[ℂ] H) + F) := by
  let V : Submodule ℂ H := LinearMap.range F.toLinearMap
  have : FiniteDimensional ℂ V := hF
  let T : V →ₗ[ℂ] V := (1 + F.toLinearMap).restrict (range_one_add_invariant F le_rfl)
  have hdet : finRankDetOneAdd F = T.det := rfl
  constructor
  · intro hne
    let bV := stdOrthonormalBasis ℂ V
    let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
      LinearMap.toMatrix bV.toBasis bV.toBasis T
    have hM_det : M.det ≠ 0 := by
      rw [LinearMap.det_toMatrix bV.toBasis T]
      exact hdet ▸ hne
    have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM_det
    let Tinv : V →ₗ[ℂ] V := (LinearMap.toMatrix bV.toBasis bV.toBasis).symm M⁻¹
    have hT_inv : T ∘ₗ Tinv = 1 := by
      apply (LinearMap.toMatrix bV.toBasis bV.toBasis).injective
      rw [LinearMap.toMatrix_comp bV.toBasis bV.toBasis bV.toBasis, LinearMap.toMatrix_one,
        LinearEquiv.apply_symm_apply]
      exact Matrix.mul_nonsing_inv M hM_unit
    have hinv_T : Tinv ∘ₗ T = 1 := by
      apply (LinearMap.toMatrix bV.toBasis bV.toBasis).injective
      rw [LinearMap.toMatrix_comp bV.toBasis bV.toBasis bV.toBasis, LinearMap.toMatrix_one,
        LinearEquiv.apply_symm_apply]
      exact Matrix.nonsing_inv_mul M hM_unit
    let R₀ : H →L[ℂ] V :=
      (Tinv.toContinuousLinearMap).comp (F.codRestrict V (LinearMap.mem_range_self _))
    let invF : H →L[ℂ] H := 1 - V.subtypeL.comp R₀
    refine ⟨⟨1 + F, invF, ?_, ?_⟩, rfl⟩
    · ext x
      have hFx : (1 + F) (Tinv ⟨F x, LinearMap.mem_range_self _ x⟩ : H) = F x :=
        congrArg Subtype.val
          (LinearMap.congr_fun hT_inv ⟨F x, LinearMap.mem_range_self _ x⟩)
      change (1 + F) (x - (Tinv ⟨F x, LinearMap.mem_range_self _ x⟩ : H)) = x
      rw [map_sub, hFx]
      change (x + F x) - F x = x
      abel
    · ext x
      have hFx : (Tinv ⟨F ((1 + F) x), LinearMap.mem_range_self _ _⟩ : H) = F x := by
        have harg : T ⟨F x, LinearMap.mem_range_self _ x⟩ =
            ⟨F ((1 + F) x), LinearMap.mem_range_self _ _⟩ := by
          apply Subtype.ext
          change F x + F (F x) = F (x + F x)
          exact (map_add F x (F x)).symm
        rw [← harg]
        exact congrArg Subtype.val
          (LinearMap.congr_fun hinv_T ⟨F x, LinearMap.mem_range_self _ x⟩)
      change (1 + F) x - (Tinv ⟨F ((1 + F) x), LinearMap.mem_range_self _ _⟩ : H) = x
      rw [hFx]
      change (x + F x) - F x = x
      abel
  · rintro ⟨u, hu⟩
    have hinj : Function.Injective T := by
      intro v₁ v₂ hv
      have heq : (1 + F) (v₁ : H) = (1 + F) (v₂ : H) := congrArg Subtype.val hv
      have heq' : (u : H →L[ℂ] H) (v₁ : H) = (u : H →L[ℂ] H) (v₂ : H) := by
        simpa [hu] using heq
      let ui : H →L[ℂ] H := ((u⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)
      have hinv := congrArg ui heq'
      have h1 : ui ((u : H →L[ℂ] H) (v₁ : H)) = (v₁ : H) :=
        congrArg (fun f : H →L[ℂ] H => f (v₁ : H)) u.inv_mul
      have h2 : ui ((u : H →L[ℂ] H) (v₂ : H)) = (v₂ : H) :=
        congrArg (fun f : H →L[ℂ] H => f (v₂ : H)) u.inv_mul
      exact Subtype.ext (h1.symm.trans (hinv.trans h2))
    have hsurj : Function.Surjective T := LinearMap.injective_iff_surjective.mp hinj
    let eT : V ≃ₗ[ℂ] V := LinearEquiv.ofBijective T ⟨hinj, hsurj⟩
    have hcomp : T ∘ₗ eT.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => eT.apply_symm_apply v
    have hmul_det := congrArg LinearMap.det hcomp
    rw [LinearMap.det_comp, LinearMap.det_id] at hmul_det
    rw [hdet]
    exact left_ne_zero_of_mul_eq_one hmul_det

/-- Finite-rank Feshbach reduction bridging `RelativeFredholmDeterminant.feshbach_det_reduction`. -/
theorem finRankDetOneAdd_feshbach_reduction {Hᵣ : Type*} [NormedAddCommGroup Hᵣ]
    [InnerProductSpace ℂ Hᵣ] [CompleteSpace Hᵣ] [FiniteDimensional ℂ Hᵣ]
    {ι r : Type*} [Fintype ι] [DecidableEq ι] [Fintype r] [DecidableEq r]
    (bᵣ : Module.Basis r ℂ Hᵣ)
    (A Ai : Matrix ι ι ℂ) (hA : A * Ai = 1)
    (U : Matrix ι r ℂ) (V₀ : Matrix r ι ℂ) (F : Hᵣ →L[ℂ] Hᵣ)
    (hF : LinearMap.toMatrix bᵣ bᵣ F.toLinearMap = V₀ * Ai * U) :
    (A + U * V₀).det = A.det * finRankDetOneAdd F := by
  have hf := feshbach_det_reduction hA U V₀
  rw [hf, finRankDetOneAdd_eq_matrix_det bᵣ F, hF]

end FinRankDeterminant

section HadamardAndLipschitz

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma posDef_det_re_le_prod_diag :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ), M.PosDef →
      M.det.re ≤ ∏ i, (M i i).re := by
  intro n
  induction n with
  | zero =>
    intro M _
    simp
  | succ n ih =>
    intro M hM
    let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    let N : Matrix (Fin n ⊕ Fin 1) (Fin n ⊕ Fin 1) ℂ := M.submatrix e e
    have hN : N.PosDef := hM.submatrix e.injective
    let B : Matrix (Fin n) (Fin n) ℂ := N.toBlocks₁₁
    let c : Matrix (Fin n) (Fin 1) ℂ := N.toBlocks₁₂
    let c' : Matrix (Fin 1) (Fin n) ℂ := N.toBlocks₂₁
    let d : Matrix (Fin 1) (Fin 1) ℂ := N.toBlocks₂₂
    have hB : B.PosDef := hN.submatrix Sum.inl_injective
    have hB_unit : IsUnit B := hB.posSemidef.posDef_iff_isUnit.mp hB
    have hB_inv : B * B⁻¹ = 1 :=
      Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB_unit)
    have hschur := schur_block_det_eq hB_inv c c' d
    have hN_det : N.det = M.det := Matrix.det_submatrix_equiv_self e M
    have hN_blocks : N.det = B.det * (d - c' * B⁻¹ * c).det := by
      simpa [B, c, c', d, Matrix.fromBlocks_toBlocks] using hschur
    let v : Fin n → ℂ := fun i => c i 0
    let w : Fin n → ℂ := B⁻¹ *ᵥ v
    have hquad : (c' * B⁻¹ * c) 0 0 = star v ⬝ᵥ w := by
      simp only [Matrix.mul_apply, c', c, Matrix.toBlocks₂₁, Matrix.toBlocks₁₂]
      have hher : ∀ i : Fin n, N (Sum.inr 0) (Sum.inl i) = star (N (Sum.inl i) (Sum.inr 0)) := by
        intro i
        exact (hN.isHermitian.apply (Sum.inr 0) (Sum.inl i)).symm
      simp only [v, w, Matrix.mulVec, dotProduct, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      change N (Sum.inr 0) (Sum.inl j) * B⁻¹ j i * N (Sum.inl i) (Sum.inr 0) =
        star (N (Sum.inl j) (Sum.inr 0)) * (B⁻¹ j i * N (Sum.inl i) (Sum.inr 0))
      rw [hher j, mul_assoc]
    have hBw : B *ᵥ w = v := by
      dsimp [w]
      rw [Matrix.mulVec_mulVec, hB_inv, Matrix.one_mulVec]
    have hquad_nonneg : 0 ≤ (star v ⬝ᵥ w).re := by
      have heq : star v ⬝ᵥ w = star w ⬝ᵥ (B *ᵥ w) := by
        calc star v ⬝ᵥ w
            = star (B *ᵥ w) ⬝ᵥ w := by rw [hBw]
          _ = (star w ᵥ* Bᴴ) ⬝ᵥ w := by rw [Matrix.star_mulVec]
          _ = (star w ᵥ* B) ⬝ᵥ w := by rw [hB.isHermitian]
          _ = star w ⬝ᵥ (B *ᵥ w) := (Matrix.dotProduct_mulVec _ _ _).symm
      rw [heq]
      exact hB.posSemidef.re_dotProduct_nonneg w
    have hB_pos : 0 < B.det := lt_of_le_of_ne hB.posSemidef.det_nonneg
      (hB.posSemidef.posDef_iff_det_ne_zero.mp hB).symm
    have hN_pos : 0 < N.det := lt_of_le_of_ne hN.posSemidef.det_nonneg
      (hN.posSemidef.posDef_iff_det_ne_zero.mp hN).symm
    have hB_re : 0 < B.det.re ∧ B.det.im = 0 :=
      let h := Complex.pos_iff.mp hB_pos; ⟨h.1, h.2.symm⟩
    have hN_re : 0 < N.det.re ∧ N.det.im = 0 :=
      let h := Complex.pos_iff.mp hN_pos; ⟨h.1, h.2.symm⟩
    let s : ℂ := (d - c' * B⁻¹ * c).det
    have hs_val : s = d 0 0 - star v ⬝ᵥ w := by
      dsimp [s]
      rw [Matrix.det_fin_one, Matrix.sub_apply, hquad]
    have hdet_re : N.det.re = B.det.re * s.re := by
      have hm := congrArg Complex.re hN_blocks
      rw [Complex.mul_re, hB_re.2, zero_mul, sub_zero] at hm
      exact hm
    have hs_nonneg : 0 ≤ s.re := by
      nlinarith [hN_re.1, hB_re.1, hdet_re]
    have hd_ge : s.re ≤ (d 0 0).re := by
      rw [hs_val, Complex.sub_re]
      linarith
    have hB_le : B.det.re ≤ ∏ i : Fin n, (B i i).re := ih B hB
    have hprod_eq : (∏ i : Fin n, (B i i).re) * (d 0 0).re =
        ∏ i : Fin (n + 1), (M i i).re := by
      rw [Fin.prod_univ_castSucc]
      congr 1
    rw [← hN_det, hdet_re, ← hprod_eq]
    calc B.det.re * s.re
        ≤ B.det.re * (d 0 0).re := mul_le_mul_of_nonneg_left hd_ge hB_re.1.le
      _ ≤ (∏ i : Fin n, (B i i).re) * (d 0 0).re :=
          mul_le_mul_of_nonneg_right hB_le (hs_nonneg.trans hd_ge)

private lemma posSemidef_det_re_le_prod_diag {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    A.det.re ≤ ∏ i, (A i i).re := by
  have hpd : ∀ t : ℝ, 0 < t → (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
    intro t ht
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx => ?_⟩
    · exact hA.isHermitian.add (by simp [Matrix.IsHermitian])
    · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
      have h1 := hA.dotProduct_mulVec_nonneg x
      have h2 : 0 < (t : ℂ) * (star x ⬝ᵥ x) := by
        have hxx : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hpos : 0 < (star x ⬝ᵥ x).re := by
          have : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
          rcases this with ⟨i, hi⟩
          simp only [dotProduct, Pi.star_apply, hxx, Complex.re_sum, Complex.ofReal_re]
          exact Finset.sum_pos' (fun j _ => sq_nonneg _)
            ⟨i, Finset.mem_univ i, sq_pos_iff.mpr (norm_ne_zero_iff.mpr hi)⟩
        have him : 0 = (star x ⬝ᵥ x).im := by
          simp only [dotProduct, Pi.star_apply, hxx, Complex.im_sum,
            Complex.ofReal_im, Finset.sum_const_zero]
        have hposC : 0 < star x ⬝ᵥ x := Complex.pos_iff.mpr ⟨hpos, him⟩
        have htC : (0 : ℂ) < (t : ℂ) := Complex.pos_iff.mpr ⟨ht, rfl⟩
        exact mul_pos htC hposC
      exact add_pos_of_nonneg_of_pos h1 h2
  have ht1 : Filter.Tendsto (fun t : ℝ => (A + (t : ℂ) • 1).det.re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds A.det.re) := by
    have hcont : Continuous (fun t : ℝ => (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re) :=
      Complex.continuous_re.comp ((continuous_id.matrix_det).comp
        (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)))
    have h0 : Filter.Tendsto (fun t : ℝ => (A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re)
        (nhds 0) (nhds A.det.re) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  have ht2 : Filter.Tendsto (fun t : ℝ => ∏ i : Fin n, ((A + (t : ℂ) • 1) i i).re)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ i : Fin n, (A i i).re)) := by
    have hcont : Continuous (fun t : ℝ =>
        ∏ i : Fin n, ((A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i i).re) :=
      continuous_finsetProd Finset.univ fun i _ => Complex.continuous_re.comp
        (((continuous_apply i).comp ((continuous_apply i).comp
          (continuous_const.add (Complex.continuous_ofReal.smul continuous_const)))))
    have h0 : Filter.Tendsto
        (fun t : ℝ => ∏ i : Fin n, ((A + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) i i).re)
        (nhds 0) (nhds (∏ i : Fin n, (A i i).re)) := by
      simpa using hcont.tendsto 0
    exact h0.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto ht1 ht2
    (eventually_nhdsWithin_of_forall fun t ht => posDef_det_re_le_prod_diag _ (hpd t ht))

/-- **Hadamard's Determinant Inequality** on any finite-dimensional complex inner product space. -/
theorem norm_det_le_prod_orthonormalBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V) (f : V →ₗ[ℂ] V) :
    ‖f.det‖ ≤ ∏ i, ‖f (b i)‖ := by
  have hnd : f.normDet ^ 2 = (Matrix.gram ℂ (fun i => f (b i))).det.re := by
    have hg := f.normDet_sq_eq_det_gram b
    have hre := congrArg Complex.re hg
    change ((f.normDet ^ 2 : ℝ) : ℂ).re = (Matrix.gram ℂ (fun i => f (b i))).det.re at hre
    rw [Complex.ofReal_re] at hre
    exact hre
  have hhad := posSemidef_det_re_le_prod_diag _ (Matrix.posSemidef_gram ℂ (fun i => f (b i)))
  have hdiag : (∏ i : Fin n, (Matrix.gram ℂ (fun j => f (b j)) i i).re) =
      (∏ i : Fin n, ‖f (b i)‖) ^ 2 := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [Matrix.gram_apply, norm_sq_eq_re_inner (𝕜 := ℂ)]
  have hsq : f.normDet ^ 2 ≤ (∏ i, ‖f (b i)‖) ^ 2 := by
    rw [hnd, ← hdiag]
    exact hhad
  rw [← f.normDet_eq_norm_det]
  exact le_of_sq_le_sq hsq (Finset.prod_nonneg fun _ _ => norm_nonneg _)

omit [CompleteSpace H] in
private lemma orthonormal_finset_sum_norm_sq {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (v : ι → H) (hv : ∀ i ∈ s, ∀ j ∈ s, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) (c : ι → ℂ) :
    ‖∑ i ∈ s, c i • v i‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
  have hC : ((‖∑ i ∈ s, c i • v i‖ ^ 2 : ℝ) : ℂ) = ∑ i ∈ s, ((‖c i‖ ^ 2 : ℝ) : ℂ) := by
    have hsq : ∀ z : H, ((‖z‖ ^ 2 : ℝ) : ℂ) = ⟪z, z⟫_ℂ := fun z => by
      rw [← inner_self_ofReal_re (𝕜 := ℂ) z, ← norm_sq_eq_re_inner (𝕜 := ℂ) z]
      rfl
    rw [hsq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum]
    have hterm : ∀ j ∈ s, ⟪c i • v i, c j • v j⟫_ℂ =
        if j = i then ((‖c i‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro j hj
      rw [inner_smul_left, inner_smul_right]
      by_cases hij : j = i
      · subst hij
        have hvv : ⟪v j, v j⟫_ℂ = 1 := (hv j hi j hj).trans (by simp)
        rw [hvv, mul_one, Complex.conj_mul', ← Complex.ofReal_pow]
        simp only [↓reduceIte]
      · have hne : i ≠ j := fun h => hij h.symm
        simp [hv i hi j hj, hne, hij]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hi]
  exact_mod_cast hC

omit [CompleteSpace H] in
private lemma orthonormal_bessel_finset {ι : Type*} [DecidableEq ι] (s : Finset ι) (v : ι → H)
    (hv : ∀ i ∈ s, ∀ j ∈ s, ⟪v i, v j⟫_ℂ = if i = j then 1 else 0) (x : H) :
    ∑ i ∈ s, ‖⟪v i, x⟫_ℂ‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  let p : H := ∑ i ∈ s, ⟪v i, x⟫_ℂ • v i
  have horth : ⟪p, x - p⟫_ℂ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    simp only [p, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    congr 1
    rw [inner_sum]
    have hsum : (∑ j ∈ s, ⟪v j, x⟫_ℂ * ⟪v i, v j⟫_ℂ) = ⟪v i, x⟫_ℂ := by
      have hterm : ∀ j ∈ s, ⟪v j, x⟫_ℂ * ⟪v i, v j⟫_ℂ = if j = i then ⟪v i, x⟫_ℂ else 0 := by
        intro j hj
        by_cases hij : j = i
        · subst hij
          have hvv : ⟪v j, v j⟫_ℂ = 1 := (hv j hi j hj).trans (by simp)
          rw [hvv, mul_one]
          simp
        · have hne : i ≠ j := fun h => hij h.symm
          simp [hv i hi j hj, hne, hij]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']; simp [hi]
    simpa [inner_smul_right] using hsum.symm
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (x - p) horth
  simp only [← sq] at hpyth
  have hadd : p + (x - p) = x := by abel
  rw [hadd, orthonormal_finset_sum_norm_sq s v hv] at hpyth
  nlinarith [sq_nonneg ‖x - p‖]

private lemma sum_norm_orthonormal_images_le_traceNorm {W : Submodule ℂ H}
    [FiniteDimensional ℂ W] {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ W) (F : H →L[ℂ] H)
    (hF : F ∈ traceClassIdeal H)
    (horth : ∀ i j : Fin n, i ≠ j → ⟪F (b i : H), F (b j : H)⟫_ℂ = 0) :
    ∑ i, ‖F (b i : H)‖ ≤ traceNorm F := by
  classical
  let s := Finset.univ.filter fun i : Fin n => F (b i : H) ≠ 0
  let c : Fin n → H := fun i => (‖F (b i : H)‖⁻¹ : ℂ) • F (b i : H)
  let U : H →L[ℂ] H := ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i : H) (c i)
  have hc_ortho : ∀ i ∈ s, ∀ j ∈ s, ⟪c i, c j⟫_ℂ = if i = j then 1 else 0 := by
    intro i hi j hj
    have hi0 : F (b i : H) ≠ 0 := (Finset.mem_filter.mp hi).2
    split_ifs with hij
    · subst hij
      have hc_norm : ‖c i‖ = 1 := by
        dsimp only [c]
        rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi0)]
      rw [← inner_self_ofReal_re (𝕜 := ℂ) (c i), ← norm_sq_eq_re_inner (𝕜 := ℂ) (c i),
        hc_norm, one_pow]
      simp
    · simp only [c, inner_smul_left, inner_smul_right, horth i j hij, mul_zero]
  have hb_ortho : ∀ i ∈ s, ∀ j ∈ s, ⟪(b i : H), (b j : H)⟫_ℂ = if i = j then 1 else 0 := by
    intro i _ j _
    change ⟪b i, b j⟫_ℂ = if i = j then 1 else 0
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hU_norm : ‖U‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    have hsq : ‖U x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have hUx : U x = ∑ i ∈ s, ⟪c i, x⟫_ℂ • (b i : H) := by
        simp [U, sum_apply, InnerProductSpace.rankOne_apply]
      rw [hUx, orthonormal_finset_sum_norm_sq s (fun i => (b i : H)) hb_ortho]
      exact orthonormal_bessel_finset s c hc_ortho x
    exact le_of_sq_le_sq hsq (norm_nonneg x)
  have htr : opTrace (U * F) = ((∑ i : Fin n, ‖F (b i : H)‖ : ℝ) : ℂ) := by
    have hmul : U * F = ∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i : H)
        (ContinuousLinearMap.adjoint F (c i)) := by
      ext x
      simp only [U, mul_apply_eq_comp, sum_apply,
        InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
    rw [hmul]
    have hsum_tr : opTrace (∑ i ∈ s, InnerProductSpace.rankOne ℂ (b i : H)
        (ContinuousLinearMap.adjoint F (c i))) =
        ∑ i ∈ s, opTrace (InnerProductSpace.rankOne ℂ (b i : H)
          (ContinuousLinearMap.adjoint F (c i))) := by
      clear hmul
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, opTrace_add (rankOne_mem_traceClass _ _)
          ((traceClassIdeal H).sum_mem fun _ _ => rankOne_mem_traceClass _ _), ih]
    rw [hsum_tr]
    have hterm : ∀ i ∈ s, opTrace (InnerProductSpace.rankOne ℂ (b i : H)
        (ContinuousLinearMap.adjoint F (c i))) = (‖F (b i : H)‖ : ℂ) := by
      intro i hi
      have hi0 : F (b i : H) ≠ 0 := (Finset.mem_filter.mp hi).2
      rw [opTrace_rankOne, ContinuousLinearMap.adjoint_inner_left]
      have hsq : ⟪F (b i : H), F (b i : H)⟫_ℂ = ((‖F (b i : H)‖ ^ 2 : ℝ) : ℂ) := by
        rw [← inner_self_ofReal_re (𝕜 := ℂ) (F (b i : H)),
          ← norm_sq_eq_re_inner (𝕜 := ℂ) (F (b i : H))]
        rfl
      simp only [c, inner_smul_left, hsq, map_inv₀, Complex.conj_ofReal]
      rw [Complex.ofReal_pow]
      have hn : (‖F (b i : H)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hi0)
      field_simp [hn]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · push Not at h; simp [h]
  have hbd := norm_opTrace_mul_le U hF
  rw [htr] at hbd
  have hnorm_val : ‖((∑ i : Fin n, ‖F (b i : H)‖ : ℝ) : ℂ)‖ = ∑ i : Fin n, ‖F (b i : H)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  rw [hnorm_val] at hbd
  exact hbd.trans ((mul_le_mul_of_nonneg_right hU_norm (traceNorm_nonneg F)).trans_eq (one_mul _))

/-- Exponential bound for finite-rank Fredholm determinants: `‖det(1 + F)‖ ≤ exp(‖F‖₁)`. -/
theorem norm_finRankDetOneAdd_le_exp_traceNorm {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    ‖finRankDetOneAdd F‖ ≤ Real.exp (traceNorm F) := by
  let W : Submodule ℂ H :=
    LinearMap.range F.toLinearMap ⊔ LinearMap.range (ContinuousLinearMap.adjoint F).toLinearMap
  have : FiniteDimensional ℂ F.toLinearMap.range := hF
  have : FiniteDimensional ℂ (ContinuousLinearMap.adjoint F).toLinearMap.range :=
    isFiniteRank_adjoint hF
  have hW : LinearMap.range F.toLinearMap ≤ W := le_sup_left
  rw [finRankDetOneAdd_eq_det_on_submodule hW]
  let F_W : W →ₗ[ℂ] W := F.toLinearMap.restrict fun x _ => hW (LinearMap.mem_range_self _ x)
  have h1F : (1 + F.toLinearMap).restrict (range_one_add_invariant F hW) = 1 + F_W := by
    ext ⟨x, hx⟩; rfl
  rw [h1F]
  let S := F_W.isSymmetric_adjoint_comp_self
  let b := S.eigenvectorBasis rfl
  have horth : ∀ i j : Fin (Module.finrank ℂ W), i ≠ j →
      ⟪F (b i : H), F (b j : H)⟫_ℂ = 0 := by
    intro i j hij
    have h1 : ⟪F (b i : H), F (b j : H)⟫_ℂ = ⟪F_W (b i), F_W (b j)⟫_ℂ := rfl
    rw [h1, (LinearMap.adjoint_inner_left F_W (b j) (F_W (b i))).symm]
    change ⟪(F_W.adjoint ∘ₗ F_W) (b i), b j⟫_ℂ = 0
    rw [S.apply_eigenvectorBasis rfl i, inner_smul_left]
    change _ * ⟪b i, b j⟫_ℂ = 0
    rw [orthonormal_iff_ite.mp b.orthonormal, ite_eq_right_iff.mpr fun h => absurd h hij, mul_zero]
  have hsum_le := sum_norm_orthonormal_images_le_traceNorm b F
    (isFiniteRank_mem_traceClassIdeal hF) horth
  have hhad := norm_det_le_prod_orthonormalBasis b (1 + F_W)
  have hprod : ∏ i, ‖(1 + F_W) (b i)‖ ≤ ∏ i, (1 + ‖F (b i : H)‖) := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    have hval : ‖(1 + F_W) (b i)‖ = ‖(b i : H) + F (b i : H)‖ := rfl
    rw [hval]
    refine (norm_add_le _ _).trans_eq ?_
    rw [show ‖(b i : H)‖ = ‖b i‖ from rfl, b.orthonormal.norm_eq_one]
  have hexp : ∏ i, (1 + ‖F (b i : H)‖) ≤ Real.exp (∑ i, ‖F (b i : H)‖) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    linarith [Real.add_one_le_exp ‖F (b i : H)‖]
  exact hhad.trans (hprod.trans (hexp.trans (Real.exp_le_exp.mpr hsum_le)))

private lemma orthonormalBasis_with_first {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (v₀ : W) (hv₀ : ‖v₀‖ = 1) :
    ∃ (m : ℕ) (b : OrthonormalBasis (Unit ⊕ Fin m) ℂ W), b (Sum.inl ()) = v₀ := by
  let L : Submodule ℂ W := Submodule.span ℂ {v₀}
  let bO := stdOrthonormalBasis ℂ Lᗮ
  refine ⟨Module.finrank ℂ Lᗮ, ?_⟩
  let e : Unit ⊕ Fin (Module.finrank ℂ Lᗮ) → W :=
    Sum.elim (fun _ => v₀) (fun k => (bO k : W))
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rcases i with ⟨⟩ | i <;> rcases j with ⟨⟩ | j
    · simp [e, inner_self_eq_norm_sq_to_K, hv₀]
    · simp only [e, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, ↓reduceIte]
      have h1 : v₀ ∈ L := Submodule.subset_span (Set.mem_singleton v₀)
      exact (bO j).2 _ h1
    · simp only [e, Sum.elim_inr, Sum.elim_inl, reduceCtorEq, ↓reduceIte]
      have h1 : v₀ ∈ L := Submodule.subset_span (Set.mem_singleton v₀)
      exact inner_eq_zero_symm.mpr ((bO i).2 _ h1)
    · simp only [e, Sum.elim_inr, Sum.inr.injEq]
      have hbo : ⟪(bO i : W), (bO j : W)⟫_ℂ = ⟪bO i, bO j⟫_ℂ := rfl
      rw [hbo, orthonormal_iff_ite.mp bO.orthonormal]
  have he_span : ⊤ ≤ Submodule.span ℂ (Set.range e) := by
    intro w _
    have hdec := L.starProjection_add_starProjection_orthogonal w
    rw [← hdec]
    refine Submodule.add_mem _ ?_ ?_
    · have hmem : L.starProjection w ∈ L := Submodule.starProjection_apply_mem L w
      rw [Submodule.mem_span_singleton] at hmem
      rcases hmem with ⟨c, hc⟩
      rw [← hc]
      exact Submodule.smul_mem _ c (Submodule.subset_span ⟨Sum.inl (), rfl⟩)
    · have hmem : Lᗮ.starProjection w ∈ Lᗮ := Submodule.starProjection_apply_mem Lᗮ w
      have hrepr := bO.sum_repr' ⟨Lᗮ.starProjection w, hmem⟩
      have hcoe : Lᗮ.starProjection w =
          ∑ k, ⟪bO k, ⟨Lᗮ.starProjection w, hmem⟩⟫_ℂ • (bO k : W) := by
        simpa [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hrepr).symm
      rw [hcoe]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr k, rfl⟩)
  refine ⟨OrthonormalBasis.mk he_ortho he_span, ?_⟩
  simp [e]

/-- Rank-1 perturbation bound:
`‖det(1 + F + u ⊗ v) - det(1 + F)‖ ≤ (‖u‖ * ‖v‖) * exp(‖F‖₁ + 1)`. -/
theorem norm_finRankDetOneAdd_rankOne_sub_le {F : H →L[ℂ] H} (hF : IsFiniteRank F) (u v : H) :
    ‖finRankDetOneAdd (F + InnerProductSpace.rankOne ℂ u v) - finRankDetOneAdd F‖ ≤
      (‖u‖ * ‖v‖) * Real.exp (traceNorm F + 1) := by
  by_cases hu : u = 0
  · subst hu; simp
  by_cases hv : v = 0
  · subst hv; simp
  let W : Submodule ℂ H := LinearMap.range F.toLinearMap ⊔ Submodule.span ℂ {u, v}
  have : FiniteDimensional ℂ F.toLinearMap.range := hF
  have : FiniteDimensional ℂ (Submodule.span ℂ ({u, v} : Set H)) :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  have huW : u ∈ W := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  have hvW : v ∈ W := Submodule.mem_sup_right (Submodule.subset_span (by simp))
  let v₀ : W := (‖v‖⁻¹ : ℂ) • ⟨v, hvW⟩
  have hv₀ : ‖v₀‖ = 1 := by
    simp [v₀, norm_smul, norm_ne_zero_iff.mpr hv]
  obtain ⟨m, b, hb0⟩ := orthonormalBasis_with_first v₀ hv₀
  have hFW : LinearMap.range F.toLinearMap ≤ W := le_sup_left
  have hFzW : ∀ z : ℂ, LinearMap.range (F + z • InnerProductSpace.rankOne ℂ u v).toLinearMap ≤
      W := by
    intro z
    rintro y ⟨x, hxy⟩
    rw [← hxy]
    change (F + z • InnerProductSpace.rankOne ℂ u v) x ∈ W
    simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply]
    exact W.add_mem (hFW (LinearMap.mem_range_self _ x))
      (W.smul_mem z (W.smul_mem (⟪v, x⟫_ℂ) huW))
  let f : ℂ → ℂ := fun z => finRankDetOneAdd (F + z • InnerProductSpace.rankOne ℂ u v)
  let M0 : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    LinearMap.toMatrix b.toBasis b.toBasis
      ((1 + F.toLinearMap).restrict (range_one_add_invariant F hFW))
  let ucol : (Unit ⊕ Fin m) → ℂ := fun i =>
    ⟪(b i : H), (‖v‖ : ℂ) • u⟫_ℂ
  have hf_eq : ∀ z : ℂ, f z = Matrix.det (Matrix.updateCol M0 (Sum.inl ())
      (fun i => M0 i (Sum.inl ()) + z * ucol i)) := by
    intro z
    dsimp [f]
    rw [finRankDetOneAdd_eq_det_on_submodule (hFzW z), ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
    have hcoe_inner : ∀ w : H, ∀ hw : w ∈ W, ⟪b i, (⟨w, hw⟩ : W)⟫_ℂ = ⟪(b i : H), w⟫_ℂ :=
      fun _ _ => rfl
    have happ : (F + z • InnerProductSpace.rankOne ℂ u v).toLinearMap (b j : H) =
        F (b j : H) + (z * ⟪v, (b j : H)⟫_ℂ) • u := by
      change (F + z • InnerProductSpace.rankOne ℂ u v) (b j : H) = _
      simp [InnerProductSpace.rankOne_apply, smul_smul]
    simp only [LinearMap.restrict_apply, LinearMap.add_apply, one_apply_eq_self]
    rw [hcoe_inner, happ]
    change ⟪(b i : H), (b j : H) + (F (b j : H) + (z * ⟪v, (b j : H)⟫_ℂ) • u)⟫_ℂ =
      M0.updateCol (Sum.inl ()) (fun i => M0 i (Sum.inl ()) + z * ucol i) i j
    have hM0_ij : M0 i j = ⟪(b i : H), (b j : H) + F (b j : H)⟫_ℂ := by
      dsimp only [M0]
      rw [LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply, b.repr_apply_apply]
      rfl
    have hinner_v : ⟪v, (b j : H)⟫_ℂ = if j = Sum.inl () then (‖v‖ : ℂ) else 0 := by
      have hv_eq : (v : H) = (‖v‖ : ℂ) • (b (Sum.inl ()) : H) := by
        rw [hb0]
        change (v : H) = (‖v‖ : ℂ) • ((‖v‖⁻¹ : ℂ) • v)
        rw [smul_smul]
        have hnv : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        field_simp [hnv]
        simp
      nth_rw 1 [hv_eq]
      rw [inner_smul_left, Complex.conj_ofReal]
      have hbo : ⟪(b (Sum.inl ()) : H), (b j : H)⟫_ℂ = ⟪b (Sum.inl ()), b j⟫_ℂ := rfl
      rw [hbo]
      by_cases hij : j = Sum.inl ()
      · subst hij
        have h11 : ⟪b (Sum.inl ()), b (Sum.inl ())⟫_ℂ = 1 :=
          (orthonormal_iff_ite.mp b.orthonormal (Sum.inl ()) (Sum.inl ())).trans (by simp)
        rw [h11, mul_one]
        simp only [↓reduceIte]
      · have hne : Sum.inl () ≠ j := fun h => hij h.symm
        have h00 : ⟪b (Sum.inl ()), b j⟫_ℂ = 0 :=
          (orthonormal_iff_ite.mp b.orthonormal (Sum.inl ()) j).trans (by simp [hne])
        rw [h00, mul_zero]
        simp only [ite_eq_right_iff.mpr fun h => absurd h hij]
    rw [Matrix.updateCol_apply]
    split_ifs with hj
    · subst hj
      simp only [hM0_ij, inner_add_right, hinner_v, ↓reduceIte, ucol, inner_smul_right]
      ring
    · simp only [hM0_ij, inner_add_right, hinner_v, ite_eq_right_iff.mpr fun h => absurd h hj,
        mul_zero, zero_smul, add_zero]
  have haff : ∀ z : ℂ, f z = f 0 + z * Matrix.det (Matrix.updateCol M0 (Sum.inl ()) ucol) := by
    intro z
    have h0 : f 0 = Matrix.det M0 := by
      rw [hf_eq 0]
      congr 1
      ext i j
      rw [Matrix.updateCol_apply]
      split_ifs with hj
      · subst hj; simp
      · rfl
    have hcol : (fun i => M0 i (Sum.inl ()) + z * ucol i) =
        (fun i => M0 i (Sum.inl ())) + z • ucol := rfl
    rw [hf_eq z, hcol, Matrix.det_updateCol_add, Matrix.det_updateCol_smul,
      Matrix.updateCol_eq_self, h0]
  let C : ℂ := Matrix.det (Matrix.updateCol M0 (Sum.inl ()) ucol)
  let r : ℝ := (‖u‖ * ‖v‖)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv))
  have hr_norm : r * (‖u‖ * ‖v‖) = 1 := inv_mul_cancel₀ (ne_of_gt
    (mul_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)))
  have hbd_pm : ∀ s : ℝ, |s| = r →
      ‖f (s : ℂ)‖ ≤ Real.exp (traceNorm F + 1) := by
    intro s hs
    have hmem : F + (s : ℂ) • InnerProductSpace.rankOne ℂ u v ∈ traceClassIdeal H :=
      (traceClassIdeal H).add_mem (isFiniteRank_mem_traceClassIdeal hF)
        (smul_mem_traceClassIdeal _ (rankOne_mem_traceClass u v))
    have hfin : IsFiniteRank (F + (s : ℂ) • InnerProductSpace.rankOne ℂ u v) :=
      isFiniteRank_add hF (isFiniteRank_smul _ (isFiniteRank_rankOne u v))
    refine (norm_finRankDetOneAdd_le_exp_traceNorm hfin).trans ?_
    refine Real.exp_le_exp.mpr ?_
    refine (traceNorm_add_le (isFiniteRank_mem_traceClassIdeal hF)
      (smul_mem_traceClassIdeal _ (rankOne_mem_traceClass u v))).trans ?_
    rw [traceNorm_smul _ (rankOne_mem_traceClass u v), traceNorm_rankOne, Complex.norm_real,
      Real.norm_eq_abs, hs, hr_norm]
  have hdiff_C : f (r : ℂ) - f (-(r : ℂ)) = (2 * r : ℂ) * C := by
    rw [haff (r : ℂ), haff (-(r : ℂ))]
    ring
  have h2r_C : 2 * r * ‖C‖ ≤ 2 * Real.exp (traceNorm F + 1) := by
    have hnorm_eq : 2 * r * ‖C‖ = ‖f (r : ℂ) - f (-(r : ℂ))‖ := by
      rw [hdiff_C, norm_mul]
      congr 1
      have heq : (2 * r : ℂ) = ((2 * r : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_eq]
    calc ‖f (r : ℂ) - f (-(r : ℂ))‖
        ≤ ‖f (r : ℂ)‖ + ‖f (-(r : ℂ))‖ := norm_sub_le _ _
      _ ≤ Real.exp (traceNorm F + 1) + Real.exp (traceNorm F + 1) :=
          add_le_add (hbd_pm r (abs_of_pos hr_pos))
            (by simpa [Complex.ofReal_neg] using hbd_pm (-r) (by rw [abs_neg, abs_of_pos hr_pos]))
      _ = 2 * Real.exp (traceNorm F + 1) := by ring
  have hC_le : ‖C‖ ≤ (‖u‖ * ‖v‖) * Real.exp (traceNorm F + 1) := by
    have hrC : r * ‖C‖ ≤ Real.exp (traceNorm F + 1) := by linarith
    calc ‖C‖ = (‖u‖ * ‖v‖) * (r * ‖C‖) := by
          rw [← mul_assoc, mul_comm (‖u‖ * ‖v‖) r, hr_norm, one_mul]
      _ ≤ (‖u‖ * ‖v‖) * Real.exp (traceNorm F + 1) :=
          mul_le_mul_of_nonneg_left hrC (mul_nonneg (norm_nonneg u) (norm_nonneg v))
  have h10 : f 1 - f 0 = C := by
    rw [haff 1, one_mul, add_sub_cancel_left]
  have h1 : f 1 = finRankDetOneAdd (F + InnerProductSpace.rankOne ℂ u v) := by simp [f]
  have h0 : f 0 = finRankDetOneAdd F := by simp [f]
  rw [← h1, ← h0, h10]
  exact hC_le

private lemma norm_finRankDetOneAdd_sum_rankOne_sub_le {F : H →L[ℂ] H} (hF : IsFiniteRank F)
    {n : ℕ} (u v : Fin n → H) :
    ‖finRankDetOneAdd (F + ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) -
        finRankDetOneAdd F‖ ≤
      (∑ i, ‖u i‖ * ‖v i‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) := by
  let S : ℕ → H →L[ℂ] H := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k),
      InnerProductSpace.rankOne ℂ (u i) (v i)
  have hS_fin : ∀ k, IsFiniteRank (S k) := fun k => by
    dsimp [S]
    induction Finset.univ.filter (fun i : Fin n => (i : ℕ) < k) using Finset.induction_on with
    | empty => simpa using isFiniteRank_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact isFiniteRank_add (isFiniteRank_rankOne _ _) ih
  have hS_norm : ∀ k, traceNorm (S k) ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    intro k
    dsimp [S]
    have hle : ∀ s : Finset (Fin n),
        traceNorm (∑ i ∈ s, InnerProductSpace.rankOne ℂ (u i) (v i)) ≤
          ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        refine (traceNorm_add_le (rankOne_mem_traceClass _ _)
          ((traceClassIdeal H).sum_mem fun _ _ => rankOne_mem_traceClass _ _)).trans ?_
        rw [traceNorm_rankOne]
        exact add_le_add le_rfl ih
    refine (hle _).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hstep : ∀ k : Fin n,
      ‖finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k)‖ ≤
        (‖u k‖ * ‖v k‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) := by
    intro k
    have hS_eq : S (k + 1) = S k + InnerProductSpace.rankOne ℂ (u k) (v k) := by
      dsimp [S]
      have hfil : (Finset.univ.filter fun i : Fin n => (i : ℕ) < k + 1) =
          insert k (Finset.univ.filter fun i : Fin n => (i : ℕ) < k) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        omega
      rw [hfil, Finset.sum_insert (by simp), add_comm]
    rw [hS_eq, ← add_assoc]
    refine (norm_finRankDetOneAdd_rankOne_sub_le
      (isFiniteRank_add hF (hS_fin k)) (u k) (v k)).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    linarith [traceNorm_add_le (isFiniteRank_mem_traceClassIdeal hF)
      (isFiniteRank_mem_traceClassIdeal (hS_fin k)), hS_norm k]
  have h0 : S 0 = 0 := by simp [S]
  have hn : S n = ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i) := by
    dsimp [S]
    have hfil : (Finset.univ.filter fun i : Fin n => (i : ℕ) < n) = Finset.univ := by
      ext i; simp
    rw [hfil]
  have htel : finRankDetOneAdd (F + S n) - finRankDetOneAdd (F + S 0) =
      ∑ k ∈ Finset.range n,
        (finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k)) := by
    rw [Finset.sum_range_sub (fun k => finRankDetOneAdd (F + S k))]
  have hsum_bd : ∑ k ∈ Finset.range n,
      ‖finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k)‖ ≤
      (∑ i, ‖u i‖ * ‖v i‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      ‖finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k)‖)]
    calc ∑ k : Fin n, ‖finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k)‖
        ≤ ∑ k : Fin n,
            (‖u k‖ * ‖v k‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) :=
          Finset.sum_le_sum fun k _ => hstep k
      _ = (∑ i, ‖u i‖ * ‖v i‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) := by
          rw [← Finset.sum_mul]
  calc ‖finRankDetOneAdd (F + ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i)) -
        finRankDetOneAdd F‖
      = ‖finRankDetOneAdd (F + S n) - finRankDetOneAdd (F + S 0)‖ := by
        rw [hn, h0, add_zero]
    _ = ‖∑ k ∈ Finset.range n,
          (finRankDetOneAdd (F + S (k + 1)) - finRankDetOneAdd (F + S k))‖ := by
        rw [htel]
    _ ≤ (∑ i, ‖u i‖ * ‖v i‖) * Real.exp (traceNorm F + (∑ i, ‖u i‖ * ‖v i‖) + 1) :=
        (norm_sum_le _ _).trans hsum_bd

private lemma exists_rankOne_sum_of_isFiniteRank {D : H →L[ℂ] H} (hD : IsFiniteRank D) :
    ∃ (n : ℕ) (u v : Fin n → H),
      D = ∑ i, InnerProductSpace.rankOne ℂ (u i) (v i) ∧
        ∑ i, ‖u i‖ * ‖v i‖ ≤ traceNorm D := by
  let W : Submodule ℂ H :=
    LinearMap.range D.toLinearMap ⊔ LinearMap.range (ContinuousLinearMap.adjoint D).toLinearMap
  have : FiniteDimensional ℂ D.toLinearMap.range := hD
  have : FiniteDimensional ℂ (ContinuousLinearMap.adjoint D).toLinearMap.range :=
    isFiniteRank_adjoint hD
  have hW : LinearMap.range D.toLinearMap ≤ W := le_sup_left
  let D_W : W →ₗ[ℂ] W := D.toLinearMap.restrict fun x _ => hW (LinearMap.mem_range_self _ x)
  let S := D_W.isSymmetric_adjoint_comp_self
  let b := S.eigenvectorBasis rfl
  refine ⟨Module.finrank ℂ W, fun i => D (b i : H), fun i => (b i : H), ?_, ?_⟩
  · ext x
    have hdec := W.starProjection_add_starProjection_orthogonal x
    have horth_D : D (Wᗮ.starProjection x) = 0 := by
      refine ext_inner_left ℂ fun y => ?_
      rw [← ContinuousLinearMap.adjoint_inner_left, inner_zero_right]
      have hyW : ContinuousLinearMap.adjoint D y ∈ W :=
        Submodule.mem_sup_right (LinearMap.mem_range_self _ y)
      exact (Submodule.starProjection_apply_mem Wᗮ x) _ hyW
    have hW_x : D x = D (W.starProjection x) := by
      conv_lhs => rw [← hdec]
      rw [map_add, horth_D, add_zero]
    have hmem : W.starProjection x ∈ W := Submodule.starProjection_apply_mem W x
    have hrepr := b.sum_repr' ⟨W.starProjection x, hmem⟩
    have hcoe : W.starProjection x =
        ∑ i, ⟪(b i : H), W.starProjection x⟫_ℂ • (b i : H) := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using (congrArg Subtype.val hrepr).symm
    have hinner : ∀ i, ⟪(b i : H), W.starProjection x⟫_ℂ = ⟪(b i : H), x⟫_ℂ := by
      intro i
      conv_rhs => rw [← hdec]
      rw [inner_add_right, (Submodule.starProjection_apply_mem Wᗮ x) _ (b i).2, add_zero]
    rw [hW_x, hcoe, map_sum, sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, InnerProductSpace.rankOne_apply, hinner i]
  · have horth : ∀ i j : Fin (Module.finrank ℂ W), i ≠ j →
        ⟪D (b i : H), D (b j : H)⟫_ℂ = 0 := by
      intro i j hij
      have h1 : ⟪D (b i : H), D (b j : H)⟫_ℂ = ⟪D_W (b i), D_W (b j)⟫_ℂ := rfl
      rw [h1, (LinearMap.adjoint_inner_left D_W (b j) (D_W (b i))).symm]
      change ⟪(D_W.adjoint ∘ₗ D_W) (b i), b j⟫_ℂ = 0
      rw [S.apply_eigenvectorBasis rfl i, inner_smul_left]
      change _ * ⟪b i, b j⟫_ℂ = 0
      rw [orthonormal_iff_ite.mp b.orthonormal,
        ite_eq_right_iff.mpr fun h => absurd h hij, mul_zero]
    have hsum_le := sum_norm_orthonormal_images_le_traceNorm b D
      (isFiniteRank_mem_traceClassIdeal hD) horth
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hsum_le
    rw [show ‖(b i : H)‖ = ‖b i‖ from rfl, b.orthonormal.norm_eq_one, mul_one]

theorem norm_finRankDetOneAdd_add_sub_le {F D : H →L[ℂ] H}
    (hF : IsFiniteRank F) (hD : IsFiniteRank D) :
    ‖finRankDetOneAdd (F + D) - finRankDetOneAdd F‖ ≤
      traceNorm D * Real.exp (traceNorm F + traceNorm D + 1) := by
  rcases exists_rankOne_sum_of_isFiniteRank hD with ⟨n, u, v, rfl, hsum⟩
  refine (norm_finRankDetOneAdd_sum_rankOne_sub_le hF u v).trans ?_
  refine mul_le_mul hsum (Real.exp_le_exp.mpr (by linarith))
    (by positivity) (traceNorm_nonneg _)

/-- **Fredholm Determinant Lipschitz Estimate** on finite-rank operators:
`‖det(1 + F₁) - det(1 + F₂)‖ ≤ ‖F₁ - F₂‖₁ * exp(‖F₁‖₁ + ‖F₂‖₁ + 1)`. -/
theorem norm_finRankDetOneAdd_sub_le {F₁ F₂ : H →L[ℂ] H}
    (h1 : IsFiniteRank F₁) (h2 : IsFiniteRank F₂) :
    ‖finRankDetOneAdd F₁ - finRankDetOneAdd F₂‖ ≤
      traceNorm (F₁ - F₂) * Real.exp (traceNorm F₁ + traceNorm F₂ + 1) := by
  let D : H →L[ℂ] H := F₂ - F₁
  have hD : IsFiniteRank D := isFiniteRank_sub h2 h1
  let p : ℝ → ℂ := fun t => finRankDetOneAdd (F₁ + (t : ℂ) • D)
  let V : Submodule ℂ H := LinearMap.range F₁.toLinearMap ⊔ LinearMap.range F₂.toLinearMap
  have : FiniteDimensional ℂ F₁.toLinearMap.range := h1
  have : FiniteDimensional ℂ F₂.toLinearMap.range := h2
  have h1V : LinearMap.range F₁.toLinearMap ≤ V := le_sup_left
  have h2V : LinearMap.range F₂.toLinearMap ≤ V := le_sup_right
  have hpV : ∀ t : ℝ, LinearMap.range (F₁ + (t : ℂ) • D).toLinearMap ≤ V := by
    intro t y ⟨x, hx⟩
    rw [← hx]
    change F₁ x + (t : ℂ) • (F₂ x - F₁ x) ∈ V
    exact V.add_mem (h1V (LinearMap.mem_range_self _ x))
      (V.smul_mem _ (V.sub_mem (h2V (LinearMap.mem_range_self _ x))
        (h1V (LinearMap.mem_range_self _ x))))
  let b := stdOrthonormalBasis ℂ V
  let M1 : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    LinearMap.toMatrix b.toBasis b.toBasis
      ((1 + F₁.toLinearMap).restrict (range_one_add_invariant F₁ h1V))
  let MD : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    LinearMap.toMatrix b.toBasis b.toBasis
      (D.toLinearMap.restrict fun x _ => (V.sub_mem (h2V (LinearMap.mem_range_self _ x))
        (h1V (LinearMap.mem_range_self _ x))))
  have hp_eq : ∀ t : ℝ, p t = Matrix.det (M1 + (t : ℂ) • MD) := by
    intro t
    dsimp only [p]
    rw [finRankDetOneAdd_eq_det_on_submodule (hpV t), ← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    dsimp only [M1, MD]
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, LinearMap.toMatrix_apply,
      LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, b.coe_toBasis, b.coe_toBasis_repr_apply,
      b.coe_toBasis_repr_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
      b.repr_apply_apply, b.repr_apply_apply]
    change ⟪(b i : V), ((1 + (F₁ + (t : ℂ) • D).toLinearMap).restrict
        (range_one_add_invariant _ (hpV t))) (b j)⟫_ℂ =
      ⟪(b i : V), ((1 + F₁.toLinearMap).restrict (range_one_add_invariant F₁ h1V)) (b j)⟫_ℂ +
        (t : ℂ) * ⟪(b i : V), (D.toLinearMap.restrict _) (b j)⟫_ℂ
    simp only [LinearMap.restrict_apply, Submodule.coe_inner]
    change ⟪((b i : V) : H), (b j : H) + (F₁ (b j : H) + (t : ℂ) • D (b j : H))⟫_ℂ =
      ⟪((b i : V) : H), (b j : H) + F₁ (b j : H)⟫_ℂ +
        (t : ℂ) * ⟪((b i : V) : H), D (b j : H)⟫_ℂ
    simp only [inner_add_right, inner_smul_right]
    ring
  have hp_diff : Differentiable ℝ p := by
    have hfun : p = fun t : ℝ => ∑ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (Module.finrank ℂ V), (M1 + (t : ℂ) • MD) (σ i) i := by
      ext t
      rw [hp_eq t, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hfun]
    have hprod_diff : ∀ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
        Differentiable ℝ (fun t : ℝ =>
          ∏ i : Fin (Module.finrank ℂ V), (M1 + (t : ℂ) • MD) (σ i) i) := by
      intro σ t
      have hfactor : ∀ i : Fin (Module.finrank ℂ V),
          DifferentiableAt ℝ (fun t : ℝ => (M1 + (t : ℂ) • MD) (σ i) i) t := by
        intro i
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        exact ((differentiable_const _).add
          ((Complex.ofRealCLM.differentiable).mul_const _)) t
      exact (HasDerivAt.fun_finsetProd fun i _ => (hfactor i).hasDerivAt).differentiableAt
    have hsum_diff : Differentiable ℝ (∑ σ : Equiv.Perm (Fin (Module.finrank ℂ V)),
        fun t : ℝ => ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (Module.finrank ℂ V), (M1 + (t : ℂ) • MD) (σ i) i) :=
      Differentiable.sum fun σ _ => (hprod_diff σ).const_mul _
    convert hsum_diff using 1
    ext t
    rw [Finset.sum_apply]
  have hderiv_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖deriv p t‖ ≤ traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + 1) := by
    intro t ht
    have hhas := (hp_diff t).hasDerivAt
    have hslope := hhas.tendsto_slope_zero_right
    have hnorm_lim : Filter.Tendsto
        (fun h : ℝ => ‖h⁻¹ • (p (t + h) - p t)‖)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ‖deriv p t‖) :=
      (continuous_norm.tendsto _).comp hslope
    have hMt_bd : traceNorm (F₁ + (t : ℂ) • D) ≤ traceNorm F₁ + traceNorm F₂ := by
      have heq : F₁ + (t : ℂ) • D = ((1 - t : ℝ) : ℂ) • F₁ + (t : ℂ) • F₂ := by
        ext x
        simp only [D, add_apply, smul_apply,
          sub_apply]
        push_cast
        module
      rw [heq]
      refine (traceNorm_add_le
        (smul_mem_traceClassIdeal _ (isFiniteRank_mem_traceClassIdeal h1))
        (smul_mem_traceClassIdeal _ (isFiniteRank_mem_traceClassIdeal h2))).trans ?_
      rw [traceNorm_smul _ (isFiniteRank_mem_traceClassIdeal h1),
        traceNorm_smul _ (isFiniteRank_mem_traceClassIdeal h2),
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Real.norm_of_nonneg ht.1]
      nlinarith [traceNorm_nonneg F₁, traceNorm_nonneg F₂, ht.1, ht.2]
    have hbd_ev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        ‖h⁻¹ • (p (t + h) - p t)‖ ≤
          traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + h * traceNorm D + 1) := by
      refine eventually_nhdsWithin_of_forall fun h (hh : 0 < h) => ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
      have heq : F₁ + ((t + h : ℝ) : ℂ) • D = (F₁ + (t : ℂ) • D) + (h : ℂ) • D := by
        ext x
        simp only [add_apply, smul_apply]
        push_cast
        module
      have hstep := norm_finRankDetOneAdd_add_sub_le
        (isFiniteRank_add h1 (isFiniteRank_smul (t : ℂ) hD)) (isFiniteRank_smul (h : ℂ) hD)
      have hstep2 : ‖p (t + h) - p t‖ ≤
          (h * traceNorm D) *
            Real.exp (traceNorm (F₁ + (t : ℂ) • D) + h * traceNorm D + 1) := by
        have hsm := traceNorm_smul (h : ℂ) (isFiniteRank_mem_traceClassIdeal hD)
        rw [Complex.norm_real, Real.norm_of_nonneg hh.le] at hsm
        rw [hsm] at hstep
        change ‖finRankDetOneAdd (F₁ + ((t + h : ℝ) : ℂ) • D) -
            finRankDetOneAdd (F₁ + (t : ℂ) • D)‖ ≤ _
        rw [heq]
        exact hstep
      calc h⁻¹ * ‖p (t + h) - p t‖
          ≤ h⁻¹ * ((h * traceNorm D) *
              Real.exp (traceNorm (F₁ + (t : ℂ) • D) + h * traceNorm D + 1)) :=
            mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hh.le)
        _ = traceNorm D * Real.exp (traceNorm (F₁ + (t : ℂ) • D) + h * traceNorm D + 1) := by
            rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]
        _ ≤ traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + h * traceNorm D + 1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (traceNorm_nonneg D)
    have hlim_rhs : Filter.Tendsto
        (fun h : ℝ => traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + h * traceNorm D + 1))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + 1))) := by
      have hc : Continuous (fun h : ℝ =>
          traceNorm D * Real.exp (traceNorm F₁ + traceNorm F₂ + h * traceNorm D + 1)) := by
        continuity
      simpa using (hc.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    exact le_of_tendsto_of_tendsto hnorm_lim hlim_rhs hbd_ev
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hp_diff t).hasDerivAt.hasDerivWithinAt)
    (fun t ht => hderiv_bd t ⟨ht.1, ht.2.le⟩)
  have hp0 : p 0 = finRankDetOneAdd F₁ := by simp [p]
  have hp1 : p 1 = finRankDetOneAdd F₂ := by simp [p, D]
  rw [hp1, hp0, norm_sub_rev] at hmvt
  have hD_neg : traceNorm D = traceNorm (F₁ - F₂) := by
    rw [show F₁ - F₂ = -D by simp [D], traceNorm_neg]
  rwa [hD_neg] at hmvt

end HadamardAndLipschitz

section FredholmDetAndRelative

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def canonProj (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (s : Finset (canonBasisSet H)) : H →L[ℂ] H :=
  projFinset (canonBasis H) s

lemma canonProj_cut_isFiniteRank (s : Finset (canonBasisSet H)) (K : H →L[ℂ] H) :
    IsFiniteRank (canonProj H s * K * canonProj H s) :=
  isFiniteRank_mul_left (canonProj H s * K) (projFinset_isFiniteRank (canonBasis H) s)

lemma traceNorm_canonProj_cut_le (s : Finset (canonBasisSet H))
    {K : H →L[ℂ] H} (hK : K ∈ traceClassIdeal H) :
    traceNorm (canonProj H s * K * canonProj H s) ≤ traceNorm K := by
  refine (traceNorm_mul_right_le _ (mul_left_mem_traceClassIdeal _ hK)).trans ?_
  refine ((mul_le_mul_of_nonneg_left (norm_projFinset_le_one _ s)
    (traceNorm_nonneg _)).trans_eq (mul_one _)).trans ?_
  exact (traceNorm_mul_left_le _ hK).trans
    ((mul_le_mul_of_nonneg_right (norm_projFinset_le_one _ s)
      (traceNorm_nonneg _)).trans_eq (one_mul _))

/-- **Unconditional Infinite-Dimensional Trace-Class Fredholm Determinant `det(1 + K)`**
for any `K ∈ traceClassIdeal H` on an arbitrary complex Hilbert space `H`. -/
noncomputable def fredholmDet (K : traceClassIdeal H) : ℂ :=
  Filter.limUnder Filter.atTop
    (fun s : Finset (canonBasisSet H) =>
      finRankDetOneAdd (canonProj H s * (K : H →L[ℂ] H) * canonProj H s))

private lemma tendsto_finRankDetOneAdd_canonProj (K : traceClassIdeal H) :
    Filter.Tendsto
      (fun s : Finset (canonBasisSet H) =>
        finRankDetOneAdd (canonProj H s * (K : H →L[ℂ] H) * canonProj H s))
      Filter.atTop (nhds (fredholmDet K)) := by
  let f : Finset (canonBasisSet H) → ℂ := fun s =>
    finRankDetOneAdd (canonProj H s * (K : H →L[ℂ] H) * canonProj H s)
  have hcauchy : CauchySeq f := by
    rw [CauchySeq, Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε => ?_⟩
    let C : ℝ := Real.exp (2 * traceNorm (K : H →L[ℂ] H) + 1)
    have hC_pos : 0 < C := Real.exp_pos _
    have htend : Filter.Tendsto
        (fun s : Finset (canonBasisSet H) =>
          traceNorm (K.1 - canonProj H s * K.1 * canonProj H s))
        Filter.atTop (nhds 0) :=
      tendsto_traceNorm_projFinset (canonBasis H) K.2
    have hev := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp htend) (ε / (2 * C)) (by positivity))
    rcases hev with ⟨N, hN⟩
    refine ⟨f '' {s | N ≤ s}, Filter.image_mem_map (Filter.mem_atTop N), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hs' := hN s hs
    have ht' := hN t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceNorm_nonneg _)] at hs' ht'
    let Fs := canonProj H s * (K : H →L[ℂ] H) * canonProj H s
    let Ft := canonProj H t * (K : H →L[ℂ] H) * canonProj H t
    have hlip := norm_finRankDetOneAdd_sub_le
      (canonProj_cut_isFiniteRank s K.1) (canonProj_cut_isFiniteRank t K.1)
    have hFs_mem : Fs ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal
      (canonProj_cut_isFiniteRank s K.1)
    have hFt_mem : Ft ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal
      (canonProj_cut_isFiniteRank t K.1)
    have hdiff_le : traceNorm (Fs - Ft) ≤
        traceNorm (K.1 - Fs) + traceNorm (K.1 - Ft) := by
      have hid : Fs - Ft = (K.1 - Ft) - (K.1 - Fs) := by noncomm_ring
      rw [hid]
      exact (traceNorm_sub_le ((traceClassIdeal H).sub_mem K.2 hFt_mem)
        ((traceClassIdeal H).sub_mem K.2 hFs_mem)).trans_eq (add_comm _ _)
    have hexp_le : Real.exp (traceNorm Fs + traceNorm Ft + 1) ≤ C := by
      refine Real.exp_le_exp.mpr ?_
      linarith [traceNorm_canonProj_cut_le s K.2, traceNorm_canonProj_cut_le t K.2]
    rw [dist_eq_norm]
    calc ‖f s - f t‖
        ≤ traceNorm (Fs - Ft) * Real.exp (traceNorm Fs + traceNorm Ft + 1) := hlip
      _ ≤ (traceNorm (K.1 - Fs) + traceNorm (K.1 - Ft)) * C :=
          mul_le_mul hdiff_le hexp_le (Real.exp_pos _).le
            (add_nonneg (traceNorm_nonneg _) (traceNorm_nonneg _))
      _ < (ε / (2 * C) + ε / (2 * C)) * C := by
          refine mul_lt_mul_of_pos_right (add_lt_add hs' ht') hC_pos
      _ = ε := by field_simp [hC_pos.ne']; ring
  exact hcauchy.tendsto_limUnder

/-- Basis-independent approximation theorem: for ANY filter `L` and any family of finite-rank
operators `F_a` converging to `K` in `traceNorm`, `finRankDetOneAdd (F_a) → fredholmDet K`. -/
theorem tendsto_finRankDetOneAdd_of_tendsto_traceNorm {α : Type*} {L : Filter α} [L.NeBot]
    {K : traceClassIdeal H} {F : α → H →L[ℂ] H}
    (hFin : ∀ a, IsFiniteRank (F a))
    (hTend : Filter.Tendsto (fun a => traceNorm ((K : H →L[ℂ] H) - F a)) L (nhds 0)) :
    Filter.Tendsto (fun a => finRankDetOneAdd (F a)) L (nhds (fredholmDet K)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hF_bd : ∀ᶠ a in L, traceNorm (F a) ≤ traceNorm (K : H →L[ℂ] H) + 1 := by
    have ht := (Metric.tendsto_nhds.mp hTend) 1 zero_lt_one
    refine ht.mono fun a ha => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceNorm_nonneg _)] at ha
    have hFa : F a = K.1 - (K.1 - F a) := by noncomm_ring
    rw [hFa]
    have h1 := traceNorm_sub_le K.2
      ((traceClassIdeal H).sub_mem K.2 (isFiniteRank_mem_traceClassIdeal (hFin a)))
    linarith
  let C : ℝ := Real.exp (2 * traceNorm (K : H →L[ℂ] H) + 2)
  have hC_pos : 0 < C := Real.exp_pos _
  have hs_ev1 : ∀ᶠ s in Filter.atTop,
      dist (finRankDetOneAdd (canonProj H s * K.1 * canonProj H s)) (fredholmDet K) < ε / 2 :=
    (Metric.tendsto_nhds.mp (tendsto_finRankDetOneAdd_canonProj K)) (ε / 2) (by positivity)
  have hs_ev2 : ∀ᶠ s in Filter.atTop,
      traceNorm (K.1 - canonProj H s * K.1 * canonProj H s) < ε / (4 * C) := by
    have htend : Filter.Tendsto
        (fun s : Finset (canonBasisSet H) =>
          traceNorm (K.1 - canonProj H s * K.1 * canonProj H s))
        Filter.atTop (nhds 0) :=
      tendsto_traceNorm_projFinset (canonBasis H) K.2
    have h0 := (Metric.tendsto_nhds.mp htend) (ε / (4 * C)) (by positivity)
    refine h0.mono fun s hs => ?_
    simpa [Real.dist_eq, abs_of_nonneg (traceNorm_nonneg _)] using hs
  rcases (hs_ev1.and hs_ev2).exists with ⟨s, hs1, hs2⟩
  have ha_ev := (Metric.tendsto_nhds.mp hTend) (ε / (4 * C)) (by positivity)
  refine (ha_ev.and hF_bd).mono fun a ⟨ha1, ha2⟩ => ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceNorm_nonneg _)] at ha1
  let Fs := canonProj H s * K.1 * canonProj H s
  have hlip := norm_finRankDetOneAdd_sub_le (hFin a) (canonProj_cut_isFiniteRank s K.1)
  have hFs_mem : Fs ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal
    (canonProj_cut_isFiniteRank s K.1)
  have hFa_mem : F a ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal (hFin a)
  have hdiff_le : traceNorm (F a - Fs) ≤ traceNorm (K.1 - F a) + traceNorm (K.1 - Fs) := by
    have hid : F a - Fs = (K.1 - Fs) - (K.1 - F a) := by noncomm_ring
    rw [hid]
    exact (traceNorm_sub_le ((traceClassIdeal H).sub_mem K.2 hFs_mem)
      ((traceClassIdeal H).sub_mem K.2 hFa_mem)).trans_eq (add_comm _ _)
  have hexp_le : Real.exp (traceNorm (F a) + traceNorm Fs + 1) ≤ C := by
    refine Real.exp_le_exp.mpr ?_
    linarith [traceNorm_canonProj_cut_le s K.2]
  have hdist_Fs : dist (finRankDetOneAdd (F a)) (finRankDetOneAdd Fs) < ε / 2 := by
    rw [dist_eq_norm]
    calc ‖finRankDetOneAdd (F a) - finRankDetOneAdd Fs‖
        ≤ traceNorm (F a - Fs) * Real.exp (traceNorm (F a) + traceNorm Fs + 1) := hlip
      _ ≤ (traceNorm (K.1 - F a) + traceNorm (K.1 - Fs)) * C :=
          mul_le_mul hdiff_le hexp_le (Real.exp_pos _).le
            (add_nonneg (traceNorm_nonneg _) (traceNorm_nonneg _))
      _ < (ε / (4 * C) + ε / (4 * C)) * C :=
          mul_lt_mul_of_pos_right (add_lt_add ha1 hs2) hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']; ring
  exact (dist_triangle _ (finRankDetOneAdd Fs) _).trans_lt
    ((add_lt_add hdist_Fs hs1).trans_eq (add_halves ε))

/-- Agreement with `finRankDetOneAdd` on all finite-rank operators. -/
theorem fredholmDet_eq_finRankDetOneAdd {F : H →L[ℂ] H} (hF : IsFiniteRank F) :
    fredholmDet ⟨F, isFiniteRank_mem_traceClassIdeal hF⟩ = finRankDetOneAdd F := by
  have ht := tendsto_finRankDetOneAdd_of_tendsto_traceNorm (L := Filter.atTop)
    (K := ⟨F, isFiniteRank_mem_traceClassIdeal hF⟩) (F := fun _ : ℕ => F)
    (fun _ => hF) (by simp only [sub_self, traceNorm_zero]; exact tendsto_const_nhds)
  exact tendsto_nhds_unique ht tendsto_const_nhds

@[simp]
theorem fredholmDet_zero : fredholmDet (0 : traceClassIdeal H) = 1 := by
  rw [show (0 : traceClassIdeal H) = ⟨0, isFiniteRank_mem_traceClassIdeal isFiniteRank_zero⟩
      from rfl,
    fredholmDet_eq_finRankDetOneAdd isFiniteRank_zero, finRankDetOneAdd_zero]

theorem norm_fredholmDet_le_exp_traceNorm (K : traceClassIdeal H) :
    ‖fredholmDet K‖ ≤ Real.exp (traceNorm (K : H →L[ℂ] H)) := by
  have ht := (continuous_norm.tendsto _).comp (tendsto_finRankDetOneAdd_canonProj K)
  refine le_of_tendsto ht (Filter.Eventually.of_forall fun s => ?_)
  refine (norm_finRankDetOneAdd_le_exp_traceNorm (canonProj_cut_isFiniteRank s K.1)).trans ?_
  exact Real.exp_le_exp.mpr (traceNorm_canonProj_cut_le s K.2)

theorem norm_fredholmDet_sub_le (K₁ K₂ : traceClassIdeal H) :
    ‖fredholmDet K₁ - fredholmDet K₂‖ ≤
      traceNorm ((K₁ : H →L[ℂ] H) - (K₂ : H →L[ℂ] H)) *
        Real.exp (traceNorm (K₁ : H →L[ℂ] H) + traceNorm (K₂ : H →L[ℂ] H) + 1) := by
  have ht : Filter.Tendsto (fun s : Finset (canonBasisSet H) =>
      ‖finRankDetOneAdd (canonProj H s * K₁.1 * canonProj H s) -
        finRankDetOneAdd (canonProj H s * K₂.1 * canonProj H s)‖)
      Filter.atTop (nhds ‖fredholmDet K₁ - fredholmDet K₂‖) :=
    (continuous_norm.tendsto _).comp
      ((tendsto_finRankDetOneAdd_canonProj K₁).sub (tendsto_finRankDetOneAdd_canonProj K₂))
  have hrhs : Filter.Tendsto (fun s : Finset (canonBasisSet H) =>
      traceNorm (canonProj H s * K₁.1 * canonProj H s - canonProj H s * K₂.1 * canonProj H s) *
        Real.exp (traceNorm (K₁ : H →L[ℂ] H) + traceNorm (K₂ : H →L[ℂ] H) + 1))
      Filter.atTop (nhds (traceNorm ((K₁ : H →L[ℂ] H) - (K₂ : H →L[ℂ] H)) *
        Real.exp (traceNorm (K₁ : H →L[ℂ] H) + traceNorm (K₂ : H →L[ℂ] H) + 1))) := by
    have hdiff : Filter.Tendsto (fun s : Finset (canonBasisSet H) =>
        traceNorm (canonProj H s * K₁.1 * canonProj H s -
          canonProj H s * K₂.1 * canonProj H s))
        Filter.atTop (nhds (traceNorm (K₁.1 - K₂.1))) := by
      have hid : ∀ s, canonProj H s * K₁.1 * canonProj H s -
          canonProj H s * K₂.1 * canonProj H s =
          canonProj H s * (K₁.1 - K₂.1) * canonProj H s := fun s => by noncomm_ring
      simp_rw [hid]
      have hsub : Filter.Tendsto
          (fun s => traceNorm ((K₁.1 - K₂.1) - canonProj H s * (K₁.1 - K₂.1) * canonProj H s))
          Filter.atTop (nhds 0) :=
        tendsto_traceNorm_projFinset (canonBasis H) ((traceClassIdeal H).sub_mem K₁.2 K₂.2)
      rw [Metric.tendsto_nhds] at hsub ⊢
      intro ε hε
      refine (hsub ε hε).mono fun s hns => ?_
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (traceNorm_nonneg _)] at hns
      rw [Real.dist_eq, abs_lt]
      let A := K₁.1 - K₂.1
      let B := canonProj H s * A * canonProj H s
      have hAB1 : traceNorm B - traceNorm A ≤ traceNorm (A - B) := by
        have hB : B = A - (A - B) := by noncomm_ring
        have hA_mem : A ∈ traceClassIdeal H := (traceClassIdeal H).sub_mem K₁.2 K₂.2
        have hB_mem : B ∈ traceClassIdeal H :=
          mul_right_mem_traceClassIdeal (canonProj H s) (mul_left_mem_traceClassIdeal _ hA_mem)
        have hle := traceNorm_sub_le hA_mem ((traceClassIdeal H).sub_mem hA_mem hB_mem)
        rw [← hB] at hle
        linarith
      have hAB2 : traceNorm A - traceNorm B ≤ traceNorm (A - B) := by
        have hA : A = B + (A - B) := by noncomm_ring
        have hA_mem : A ∈ traceClassIdeal H := (traceClassIdeal H).sub_mem K₁.2 K₂.2
        have hB_mem : B ∈ traceClassIdeal H :=
          mul_right_mem_traceClassIdeal (canonProj H s) (mul_left_mem_traceClassIdeal _ hA_mem)
        have hle := traceNorm_add_le hB_mem ((traceClassIdeal H).sub_mem hA_mem hB_mem)
        rw [← hA] at hle
        linarith
      exact ⟨by linarith, by linarith⟩
    exact hdiff.mul_const _
  refine le_of_tendsto_of_tendsto' ht hrhs fun s => ?_
  refine (norm_finRankDetOneAdd_sub_le (canonProj_cut_isFiniteRank s K₁.1)
    (canonProj_cut_isFiniteRank s K₂.1)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (traceNorm_nonneg _)
  linarith [traceNorm_canonProj_cut_le s K₁.2, traceNorm_canonProj_cut_le s K₂.2]

/-- **Multiplicativity of the infinite-dimensional Fredholm determinant**:
`det((1 + K₁)(1 + K₂)) = det(1 + K₁) det(1 + K₂)` for all `K₁, K₂ ∈ S₁`. -/
theorem fredholmDet_mul (K₁ K₂ : traceClassIdeal H) :
    fredholmDet ⟨(K₁ : H →L[ℂ] H) + (K₂ : H →L[ℂ] H) + (K₁ : H →L[ℂ] H) * (K₂ : H →L[ℂ] H),
      (traceClassIdeal H).add_mem ((traceClassIdeal H).add_mem K₁.2 K₂.2)
        (mul_left_mem_traceClassIdeal K₁.1 K₂.2)⟩ =
      fredholmDet K₁ * fredholmDet K₂ := by
  let F₁ : Finset (canonBasisSet H) → H →L[ℂ] H := fun s =>
    canonProj H s * K₁.1 * canonProj H s
  let F₂ : Finset (canonBasisSet H) → H →L[ℂ] H := fun s =>
    canonProj H s * K₂.1 * canonProj H s
  have ht1 : Filter.Tendsto (fun s => traceNorm (K₁.1 - F₁ s)) Filter.atTop (nhds 0) :=
    tendsto_traceNorm_projFinset (canonBasis H) K₁.2
  have ht2 : Filter.Tendsto (fun s => traceNorm (K₂.1 - F₂ s)) Filter.atTop (nhds 0) :=
    tendsto_traceNorm_projFinset (canonBasis H) K₂.2
  have ht_mul : Filter.Tendsto
      (fun s => traceNorm ((K₁.1 + K₂.1 + K₁.1 * K₂.1) - (F₁ s + F₂ s + F₁ s * F₂ s)))
      Filter.atTop (nhds 0) := by
    have hbd : ∀ s, traceNorm ((K₁.1 + K₂.1 + K₁.1 * K₂.1) - (F₁ s + F₂ s + F₁ s * F₂ s)) ≤
        traceNorm (K₁.1 - F₁ s) + traceNorm (K₂.1 - F₂ s) +
          (traceNorm (K₁.1 - F₁ s) * ‖K₂.1‖ + ‖K₁.1‖ * traceNorm (K₂.1 - F₂ s) +
            traceNorm (K₁.1 - F₁ s) * ‖K₂.1 - F₂ s‖) := by
      intro s
      have hid : (K₁.1 + K₂.1 + K₁.1 * K₂.1) - (F₁ s + F₂ s + F₁ s * F₂ s) =
          (K₁.1 - F₁ s) + (K₂.1 - F₂ s) +
            ((K₁.1 - F₁ s) * K₂.1 + F₁ s * (K₂.1 - F₂ s)) := by noncomm_ring
      have hid2 : F₁ s * (K₂.1 - F₂ s) = K₁.1 * (K₂.1 - F₂ s) - (K₁.1 - F₁ s) * (K₂.1 - F₂ s) := by
        noncomm_ring
      have hF1_mem : F₁ s ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal
        (canonProj_cut_isFiniteRank s K₁.1)
      have hF2_mem : F₂ s ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal
        (canonProj_cut_isFiniteRank s K₂.1)
      have hd1 : K₁.1 - F₁ s ∈ traceClassIdeal H := (traceClassIdeal H).sub_mem K₁.2 hF1_mem
      have hd2 : K₂.1 - F₂ s ∈ traceClassIdeal H := (traceClassIdeal H).sub_mem K₂.2 hF2_mem
      rw [hid]
      refine (traceNorm_add_le ((traceClassIdeal H).add_mem hd1 hd2)
        ((traceClassIdeal H).add_mem (mul_right_mem_traceClassIdeal _ hd1)
          (mul_left_mem_traceClassIdeal _ hd2))).trans ?_
      refine add_le_add (traceNorm_add_le hd1 hd2) ?_
      rw [add_assoc]
      have hmul1 := traceNorm_mul_right_le K₂.1 hd1
      have hmul2 : traceNorm (F₁ s * (K₂.1 - F₂ s)) ≤
          ‖K₁.1‖ * traceNorm (K₂.1 - F₂ s) + traceNorm (K₁.1 - F₁ s) * ‖K₂.1 - F₂ s‖ := by
        rw [hid2]
        exact (traceNorm_sub_le (mul_left_mem_traceClassIdeal K₁.1 hd2)
          (mul_left_mem_traceClassIdeal (K₁.1 - F₁ s) hd2)).trans
          (add_le_add (traceNorm_mul_left_le K₁.1 hd2)
            (traceNorm_mul_right_le (K₂.1 - F₂ s) hd1))
      refine (traceNorm_add_le (mul_right_mem_traceClassIdeal _ hd1)
        (mul_left_mem_traceClassIdeal _ hd2)).trans ?_
      exact add_le_add hmul1 hmul2
    have ht_norm : Filter.Tendsto (fun s => ‖K₂.1 - F₂ s‖) Filter.atTop (nhds 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht2
        (fun _ => norm_nonneg _)
        (fun s => opNorm_le_traceNorm ((traceClassIdeal H).sub_mem K₂.2
          (isFiniteRank_mem_traceClassIdeal (canonProj_cut_isFiniteRank s K₂.1))))
    have ht_rhs : Filter.Tendsto (fun s =>
        traceNorm (K₁.1 - F₁ s) + traceNorm (K₂.1 - F₂ s) +
          (traceNorm (K₁.1 - F₁ s) * ‖K₂.1‖ + ‖K₁.1‖ * traceNorm (K₂.1 - F₂ s) +
            traceNorm (K₁.1 - F₁ s) * ‖K₂.1 - F₂ s‖)) Filter.atTop (nhds 0) := by
      simpa using ((ht1.add ht2).add (((ht1.mul_const ‖K₂.1‖).add (ht2.const_mul ‖K₁.1‖)).add
        (ht1.mul ht_norm)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun _ => traceNorm_nonneg _) hbd
  have ht_det : Filter.Tendsto (fun s => finRankDetOneAdd (F₁ s + F₂ s + F₁ s * F₂ s))
      Filter.atTop (nhds (fredholmDet ⟨(K₁ : H →L[ℂ] H) + (K₂ : H →L[ℂ] H) +
        (K₁ : H →L[ℂ] H) * (K₂ : H →L[ℂ] H),
        (traceClassIdeal H).add_mem ((traceClassIdeal H).add_mem K₁.2 K₂.2)
          (mul_left_mem_traceClassIdeal K₁.1 K₂.2)⟩)) :=
    tendsto_finRankDetOneAdd_of_tendsto_traceNorm
      (fun s => isFiniteRank_add (isFiniteRank_add (canonProj_cut_isFiniteRank s K₁.1)
        (canonProj_cut_isFiniteRank s K₂.1))
        (isFiniteRank_mul_left (F₁ s) (canonProj_cut_isFiniteRank s K₂.1)))
      ht_mul
  have ht_prod : Filter.Tendsto (fun s => finRankDetOneAdd (F₁ s) * finRankDetOneAdd (F₂ s))
      Filter.atTop (nhds (fredholmDet K₁ * fredholmDet K₂)) :=
    (tendsto_finRankDetOneAdd_canonProj K₁).mul (tendsto_finRankDetOneAdd_canonProj K₂)
  have heq : (fun s => finRankDetOneAdd (F₁ s + F₂ s + F₁ s * F₂ s)) =
      fun s => finRankDetOneAdd (F₁ s) * finRankDetOneAdd (F₂ s) := by
    ext s
    exact finRankDetOneAdd_mul (canonProj_cut_isFiniteRank s K₁.1)
      (canonProj_cut_isFiniteRank s K₂.1)
  rw [heq] at ht_det
  exact tendsto_nhds_unique ht_det ht_prod

/-- **Infinite-Dimensional Sylvester Identity** for bounded × trace-class operators:
`det(1 + A * K) = det(1 + K * A)`. -/
theorem fredholmDet_sylvester (A : H →L[ℂ] H) (K : traceClassIdeal H) :
    fredholmDet ⟨A * K.1, mul_left_mem_traceClassIdeal A K.2⟩ =
      fredholmDet ⟨K.1 * A, mul_right_mem_traceClassIdeal A K.2⟩ := by
  let F : Finset (canonBasisSet H) → H →L[ℂ] H := fun s =>
    canonProj H s * K.1 * canonProj H s
  have htK : Filter.Tendsto
      (fun s : Finset (canonBasisSet H) => traceNorm (K.1 - F s))
      Filter.atTop (nhds 0) :=
    tendsto_traceNorm_projFinset (canonBasis H) K.2
  have htL : Filter.Tendsto (fun s => traceNorm (A * K.1 - A * F s)) Filter.atTop (nhds 0) := by
    have hbd : ∀ s, traceNorm (A * K.1 - A * F s) ≤ ‖A‖ * traceNorm (K.1 - F s) := fun s => by
      rw [← mul_sub]
      exact traceNorm_mul_left_le A ((traceClassIdeal H).sub_mem K.2
        (isFiniteRank_mem_traceClassIdeal (canonProj_cut_isFiniteRank s K.1)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using htK.const_mul ‖A‖)
      (fun _ => traceNorm_nonneg _) hbd
  have htR : Filter.Tendsto (fun s => traceNorm (K.1 * A - F s * A)) Filter.atTop (nhds 0) := by
    have hbd : ∀ s, traceNorm (K.1 * A - F s * A) ≤ traceNorm (K.1 - F s) * ‖A‖ := fun s => by
      rw [← sub_mul]
      exact traceNorm_mul_right_le A ((traceClassIdeal H).sub_mem K.2
        (isFiniteRank_mem_traceClassIdeal (canonProj_cut_isFiniteRank s K.1)))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using htK.mul_const ‖A‖)
      (fun _ => traceNorm_nonneg _) hbd
  have h1 : Filter.Tendsto (fun s => finRankDetOneAdd (A * F s))
      Filter.atTop (nhds (fredholmDet ⟨A * K.1, mul_left_mem_traceClassIdeal A K.2⟩)) :=
    tendsto_finRankDetOneAdd_of_tendsto_traceNorm
      (fun s => isFiniteRank_mul_left A (canonProj_cut_isFiniteRank s K.1)) htL
  have h2 : Filter.Tendsto (fun s => finRankDetOneAdd (F s * A))
      Filter.atTop (nhds (fredholmDet ⟨K.1 * A, mul_right_mem_traceClassIdeal A K.2⟩)) :=
    tendsto_finRankDetOneAdd_of_tendsto_traceNorm
      (fun s => isFiniteRank_mul_right A (canonProj_cut_isFiniteRank s K.1)) htR
  have heq : (fun s => finRankDetOneAdd (A * F s)) = fun s => finRankDetOneAdd (F s * A) := by
    ext s
    exact finRankDetOneAdd_sylvester A (canonProj_cut_isFiniteRank s K.1)
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Infinite-Dimensional Sylvester Identity** for Hilbert–Schmidt pairs `U, V ∈ S₂`:
`det(1 + U * V) = det(1 + V * U)`. -/
theorem fredholmDet_sylvester_hs {U V : H →L[ℂ] H}
    (hU : IsHilbertSchmidt U) (hV : IsHilbertSchmidt V) :
    fredholmDet ⟨U * V, mul_mem_traceClassIdeal_of_hs hU hV⟩ =
      fredholmDet ⟨V * U, mul_mem_traceClassIdeal_of_hs hV hU⟩ := by
  let U_s : Finset (canonBasisSet H) → H →L[ℂ] H := fun s =>
    canonProj H s * U
  have htU : Filter.Tendsto (fun s => hsNorm (U - U_s s)) Filter.atTop (nhds 0) := by
    have heq : ∀ s, U - U_s s = ((1 : H →L[ℂ] H) - canonProj H s) * U := fun s => by
      dsimp [U_s]; noncomm_ring
    simp_rw [heq]
    exact tendsto_hsNorm_one_sub_projFinset_mul (canonBasis H) hU
  have hFin_U : ∀ s, IsFiniteRank (U_s s) := fun s =>
    isFiniteRank_mul_right U (projFinset_isFiniteRank (canonBasis H) s)
  have htL : Filter.Tendsto (fun s => traceNorm (U * V - U_s s * V)) Filter.atTop (nhds 0) := by
    have hbd : ∀ s, traceNorm (U * V - U_s s * V) ≤ hsNorm (U - U_s s) * hsNorm V := fun s => by
      rw [← sub_mul]
      exact traceNorm_mul_hs_le
        (isHilbertSchmidt_sub hU (isHilbertSchmidt_mul_left (canonProj H s) hU)) hV
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using htU.mul_const (hsNorm V))
      (fun _ => traceNorm_nonneg _) hbd
  have htR : Filter.Tendsto (fun s => traceNorm (V * U - V * U_s s)) Filter.atTop (nhds 0) := by
    have hbd : ∀ s, traceNorm (V * U - V * U_s s) ≤ hsNorm V * hsNorm (U - U_s s) := fun s => by
      rw [← mul_sub]
      exact traceNorm_mul_hs_le hV
        (isHilbertSchmidt_sub hU (isHilbertSchmidt_mul_left (canonProj H s) hU))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using htU.const_mul (hsNorm V))
      (fun _ => traceNorm_nonneg _) hbd
  have h1 : Filter.Tendsto (fun s => finRankDetOneAdd (U_s s * V))
      Filter.atTop (nhds (fredholmDet ⟨U * V, mul_mem_traceClassIdeal_of_hs hU hV⟩)) :=
    tendsto_finRankDetOneAdd_of_tendsto_traceNorm
      (fun s => isFiniteRank_mul_right V (hFin_U s)) htL
  have h2 : Filter.Tendsto (fun s => finRankDetOneAdd (V * U_s s))
      Filter.atTop (nhds (fredholmDet ⟨V * U, mul_mem_traceClassIdeal_of_hs hV hU⟩)) :=
    tendsto_finRankDetOneAdd_of_tendsto_traceNorm
      (fun s => isFiniteRank_mul_left V (hFin_U s)) htR
  have heq : (fun s => finRankDetOneAdd (U_s s * V)) =
      fun s => finRankDetOneAdd (V * U_s s) := by
    ext s
    exact (finRankDetOneAdd_sylvester V (hFin_U s)).symm
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Unconditional Infinite-Dimensional Fredholm Invertibility Criterion**:
`fredholmDet K ≠ 0 ↔ IsUnit (1 + (K : H →L[ℂ] H))`, proved via Feshbach finite-rank reduction. -/
theorem fredholmDet_ne_zero_iff_isUnit (K : traceClassIdeal H) :
    fredholmDet K ≠ 0 ↔ IsUnit ((1 : H →L[ℂ] H) + K.1) := by
  constructor
  · intro hne
    have ht : Filter.Tendsto
        (fun s : Finset (canonBasisSet H) =>
          traceNorm (K.1 - canonProj H s * K.1 * canonProj H s))
        Filter.atTop (nhds 0) :=
      tendsto_traceNorm_projFinset (canonBasis H) K.2
    have hev := (Metric.tendsto_nhds.mp ht) (1 / 2) (by norm_num)
    rcases hev.exists with ⟨s, hs⟩
    let F : H →L[ℂ] H := canonProj H s * K.1 * canonProj H s
    have hF_fin : IsFiniteRank F := canonProj_cut_isFiniteRank s K.1
    have hF_mem : F ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal hF_fin
    let K_small : H →L[ℂ] H := K.1 - F
    have hKs_mem : K_small ∈ traceClassIdeal H := (traceClassIdeal H).sub_mem K.2 hF_mem
    have hnorm_Ks : ‖K_small‖ < 1 := by
      have h1 : traceNorm K_small < 1 / 2 := by
        simpa [Real.dist_eq, abs_of_nonneg (traceNorm_nonneg _), F, K_small] using hs
      exact (opNorm_le_traceNorm hKs_mem).trans_lt (by linarith)
    let uA : (H →L[ℂ] H)ˣ := Units.oneSub (-K_small) (by simpa only [norm_neg] using hnorm_Ks)
    have huA_val : (uA : H →L[ℂ] H) = 1 + K_small := by
      simp [uA, sub_neg_eq_add]
    let Ai : H →L[ℂ] H := (uA⁻¹ : (H →L[ℂ] H)ˣ)
    have hAAi : (1 + K_small) * Ai = 1 := by
      rw [← huA_val]; exact uA.mul_inv
    have hAiA : Ai * (1 + K_small) = 1 := by
      rw [← huA_val]; exact uA.inv_mul
    let F' : H →L[ℂ] H := Ai * F
    have hF'_fin : IsFiniteRank F' := isFiniteRank_mul_left Ai hF_fin
    have hF'_mem : F' ∈ traceClassIdeal H := isFiniteRank_mem_traceClassIdeal hF'_fin
    have hfac : K.1 = K_small + F' + K_small * F' := by
      have h1K : (1 + K_small) * (1 + F') = 1 + K.1 := by
        calc (1 + K_small) * (1 + F')
            = (1 + K_small) + (1 + K_small) * (Ai * F) := by noncomm_ring
          _ = (1 + K_small) + ((1 + K_small) * Ai) * F := by noncomm_ring
          _ = 1 + K_small + F := by rw [hAAi, one_mul]
          _ = 1 + K.1 := by dsimp [K_small]; abel
      have h2 := congrArg (fun T : H →L[ℂ] H => T - 1) h1K.symm
      calc K.1 = (1 + K.1) - 1 := by abel
        _ = (1 + K_small) * (1 + F') - 1 := h2
        _ = K_small + F' + K_small * F' := by noncomm_ring
    have hdet_mul := fredholmDet_mul ⟨K_small, hKs_mem⟩ ⟨F', hF'_mem⟩
    have hK_eq : K = ⟨K_small + F' + K_small * F',
        (traceClassIdeal H).add_mem ((traceClassIdeal H).add_mem hKs_mem hF'_mem)
          (mul_left_mem_traceClassIdeal K_small hF'_mem)⟩ := Subtype.ext hfac
    rw [hK_eq, hdet_mul, fredholmDet_eq_finRankDetOneAdd hF'_fin] at hne
    have hF'_ne : finRankDetOneAdd F' ≠ 0 := right_ne_zero_of_mul hne
    have hF'_unit : IsUnit ((1 : H →L[ℂ] H) + F') :=
      (finRankDetOneAdd_ne_zero_iff_isUnit hF'_fin).mp hF'_ne
    have h1K_eq : (1 : H →L[ℂ] H) + K.1 = (1 + K_small) * (1 + F') := by
      rw [hfac]; noncomm_ring
    rw [h1K_eq, ← huA_val]
    exact uA.isUnit.mul hF'_unit
  · rintro ⟨u, hu⟩
    let R : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
    have hR1 : (1 + K.1) * R = 1 := by
      rw [← hu]; exact u.mul_inv
    have hK_R : R - 1 ∈ traceClassIdeal H := by
      have heq : R - 1 = -(R * K.1) := by
        have hRu : R * (1 + K.1) = 1 := by rw [← hu]; exact u.inv_mul
        calc R - 1 = R - R * (1 + K.1) := by rw [hRu]
          _ = -(R * K.1) := by noncomm_ring
      rw [heq]
      exact (traceClassIdeal H).neg_mem (mul_left_mem_traceClassIdeal R K.2)
    have hid : K.1 + (R - 1) + K.1 * (R - 1) = 0 := by
      calc K.1 + (R - 1) + K.1 * (R - 1)
          = (1 + K.1) * R - 1 := by noncomm_ring
        _ = 1 - 1 := by rw [hR1]
        _ = 0 := sub_self 1
    have hmul := fredholmDet_mul K ⟨R - 1, hK_R⟩
    have h0 : (⟨K.1 + (R - 1) + K.1 * (R - 1),
        (traceClassIdeal H).add_mem ((traceClassIdeal H).add_mem K.2 hK_R)
          (mul_left_mem_traceClassIdeal K.1 hK_R)⟩ : traceClassIdeal H) = 0 := Subtype.ext hid
    rw [h0, fredholmDet_zero] at hmul
    exact left_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

/-- Relative Fredholm determinant `det(A * B⁻¹)` for invertible bounded operators `A, B` with
`A - B ∈ traceClassIdeal H`. -/
noncomputable def relativeFredholmDet (A B : (H →L[ℂ] H)ˣ)
    (hAB : (A : H →L[ℂ] H) - B ∈ traceClassIdeal H) : ℂ :=
  fredholmDet ⟨(A : H →L[ℂ] H) * ((B⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1, by
    have heq : (A : H →L[ℂ] H) * ((B⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1 =
        ((A : H →L[ℂ] H) - B) * ((B⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
      rw [sub_mul, Units.mul_inv]
    rw [heq]
    exact mul_right_mem_traceClassIdeal _ hAB⟩

@[simp]
theorem relativeFredholmDet_self (A : (H →L[ℂ] H)ˣ)
    (hAA : (A : H →L[ℂ] H) - A ∈ traceClassIdeal H) :
    relativeFredholmDet A A hAA = 1 := by
  have hz : (A : H →L[ℂ] H) * ((A⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1 = 0 := by
    rw [Units.mul_inv, sub_self]
  have hsub : (⟨(A : H →L[ℂ] H) * ((A⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) - 1, by
      rw [hz]; exact (traceClassIdeal H).zero_mem⟩ : traceClassIdeal H) = 0 :=
    Subtype.ext hz
  unfold relativeFredholmDet
  rw [hsub, fredholmDet_zero]

/-- **Relative Fredholm Determinant Cocycle / Multiplicativity Law**:
`det(A * B⁻¹) * det(B * C⁻¹) = det(A * C⁻¹)`. -/
theorem relativeFredholmDet_mul (A B C : (H →L[ℂ] H)ˣ)
    (hAB : (A : H →L[ℂ] H) - B ∈ traceClassIdeal H)
    (hBC : (B : H →L[ℂ] H) - C ∈ traceClassIdeal H)
    (hAC : (A : H →L[ℂ] H) - C ∈ traceClassIdeal H) :
    relativeFredholmDet A B hAB * relativeFredholmDet B C hBC =
      relativeFredholmDet A C hAC := by
  unfold relativeFredholmDet
  rw [← fredholmDet_mul]
  congr 1
  apply Subtype.ext
  have hBB : (B⁻¹ : (H →L[ℂ] H)ˣ).val * B.val = 1 := B.inv_mul
  calc (A.val * (B⁻¹ : (H →L[ℂ] H)ˣ).val - 1) + (B.val * (C⁻¹ : (H →L[ℂ] H)ˣ).val - 1) +
        (A.val * (B⁻¹ : (H →L[ℂ] H)ˣ).val - 1) * (B.val * (C⁻¹ : (H →L[ℂ] H)ˣ).val - 1)
      = A.val * ((B⁻¹ : (H →L[ℂ] H)ˣ).val * B.val) * (C⁻¹ : (H →L[ℂ] H)ˣ).val - 1 := by
        noncomm_ring
    _ = A.val * (C⁻¹ : (H →L[ℂ] H)ˣ).val - 1 := by rw [hBB, mul_one]

theorem relativeFredholmDet_ne_zero (A B : (H →L[ℂ] H)ˣ)
    (hAB : (A : H →L[ℂ] H) - B ∈ traceClassIdeal H) :
    relativeFredholmDet A B hAB ≠ 0 := by
  unfold relativeFredholmDet
  rw [fredholmDet_ne_zero_iff_isUnit]
  have heq : (1 : H →L[ℂ] H) + (A.val * (B⁻¹ : (H →L[ℂ] H)ˣ).val - 1) =
      ((A * B⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by
    rw [Units.val_mul, add_sub_cancel]
  rw [heq]
  exact Units.isUnit _

/-- Finite-dimensional bridge identifying `relativeFredholmDet` with `Matrix.det (M_A * M_B⁻¹)`
(connecting directly to `RelativeFredholmDeterminant.relative_det_mul`). -/
theorem relativeFredholmDet_eq_matrix_det {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] [FiniteDimensional ℂ H']
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ H')
    (A B : (H' →L[ℂ] H')ˣ)
    (hAB : (A : H' →L[ℂ] H') - B ∈ traceClassIdeal H') :
    relativeFredholmDet A B hAB =
      Matrix.det (LinearMap.toMatrix b b A.val.toLinearMap *
        LinearMap.toMatrix b b (B⁻¹ : (H' →L[ℂ] H')ˣ).val.toLinearMap) := by
  unfold relativeFredholmDet
  have hfin : IsFiniteRank (A.val * (B⁻¹ : (H' →L[ℂ] H')ˣ).val - 1) := by
    unfold IsFiniteRank; infer_instance
  rw [fredholmDet_eq_finRankDetOneAdd hfin, finRankDetOneAdd_eq_matrix_det b,
    show (A.val * (B⁻¹ : (H' →L[ℂ] H')ˣ).val - 1).toLinearMap =
      A.val.toLinearMap ∘ₗ (B⁻¹ : (H' →L[ℂ] H')ˣ).val.toLinearMap - 1 from rfl,
    map_sub, LinearMap.toMatrix_one, add_sub_cancel, LinearMap.toMatrix_comp b b b]

end FredholmDetAndRelative

end InfoGeometry.Analysis.FredholmDeterminantTraceClass

end
