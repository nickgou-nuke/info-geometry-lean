/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
import InfoGeometry.OperatorAlgebra.KreinTwoInvolutionAngular
import InfoGeometry.OperatorAlgebra.KreinTwoInvolutionDomains
import InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
import InfoGeometry.Analysis.PotapovGinzburgAnalytic
import InfoGeometry.OperatorAlgebra.LongoModularCuttingBridge
import InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge
import InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap
import InfoGeometry.OperatorAlgebra.KreinBoostJuliaColligation
import InfoGeometry.Krein.TwoStateInvolutionProjections
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.PSeries
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Krein Analytic Uniform Contraction, Livšic–Potapov Duality, Shift Counterexamples & Spectral Gaps

This module closes the operator-analytic and Krein-space gaps identified in the
Scattering–Krein–Modular dossier and Dereziński–Gaß (2026) audit:

1. **Hilbert-Space Appendix A (`coercive_isUnit`, Prop. A.24, Uniform Contraction, Intrinsic Conjugation):**
   - Non-self-adjoint accretive Lax–Milgram `coercive_isUnit` (dropping `star M = M`).
   - Hilbert-space `IsAdmissibleInvolution` and Proposition A.24 (`maximalUniformlyPositive_of_admissible`
     and `exists_admissibleInvolution_of_maximalUniformlyPositive` via `coercive_isUnit`, the algebraic
     Schur inverse `D * (D - B^* R B) = Q`, and positive-semidefinite Cauchy–Schwarz).
   - Infinite-dimensional **uniform** strict contraction `cayley_uniform_strict_contraction`
     (`∃ δ > 0, ... ≤ (1 - δ) * ...`) and Krein complementarity `isCompl_ZPlus_ZMinus` (Prop. A.27),
     bridging directly to `KreinTwoProjectionAlgebra` and `KreinTwoInvolutionDomains`.
   - Intrinsic `IsKreinConjugation` (Prop. A.21 / Eq. A.41 without ambient-norm antiunitarity).
2. **Unilateral Shift One-Sided PG Non-Invertibility Witness (E7):**
   - On `WithLp 2 (L2Seq × L2Seq)`, `W_shift = diag(0, unilateralShift)` satisfies
     `star W_shift * fundamental P_shift * W_shift ≤ fundamental P_shift`, yet violates dual
     `Z_P`-contractivity and `¬ IsUnit (denominator P_shift W_shift)`, proving bi-`Z_P`-contractivity
     is necessary in `PotapovGinzburgCStar`.
3. **Sign-Oriented Livšic–Potapov Duality & Harris Rectangular `P A Q` Defect (E7):**
   - Exact Livšic energy balance `Θ(z) J Θ(z)^* - J = 4 (Im z) C^* R_z R_z^* C` and dual
     `Θ(z)^* J Θ(z) - J`, yielding `BiExpansive` and `‖PG_Q(Θ(z))‖ ≤ 1` (plus analyticity)
     on `Im z ≥ 0`, `BiContractive` and `‖PG_P(Θ(z))‖ ≤ 1` on `Im z ≤ 0`, and expansion witness
     for `PG_P(Θ(z))` on `Im z > 0`.
   - Rectangular Harris `P A Q` defect identity for unequal-rank projections.
4. **Operator Spectral-Gap Separation, `dS_d` Scarf Parity, Avron–Seiler–Simon & Shale (E8, E9):**
   - Genuine `WithLp 2 (L2Seq × L2Seq)` operator witnesses separating `‖B‖ < 1` from `IsUnit Υ`.
   - `dS_d` Scarf parity `cos(π (l + (d - 2) / 2)) = 0 ↔ Odd d`, non-Hadamard `|α_as| = e^{-π ν} > 0`,
     and E8 sign fixes (`∂_s R(t, s) = i R(t, s) B(s)` and Feynman `(-□ + Y - i0)⁻¹` sign).
   - Avron–Seiler–Simon odd-power trace-parity invariance `τ((P - Q)^{2m+1}) = τ(P - Q)` and
     endpoint kernel characterizations.
   - Shale `ℓ²` Hilbert–Schmidt divergence witness (`¬ Summable` while `1 - X * star X` is a unit).
-/

namespace InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic

open scoped InnerProductSpace
open Filter
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Algebra.PotapovGinzburg
open InfoGeometry.OperatorAlgebra.PotapovGinzburgCStar
open InfoGeometry.Analysis.PotapovGinzburgAnalytic
open InfoGeometry.OperatorAlgebra.KreinTwoProjectionAlgebra
open InfoGeometry.Core.IdempotentGraphGrassmannian (transitionOperator)
open InfoGeometry.Modular.InfiniteSpResRieffelA2KMSBridge (unilateralShift leftShift unilateralShift_adjoint)

/-! ## Part 1. Hilbert-Space Appendix A: Accretive Lax–Milgram, Prop. A.24, Uniform Contraction & Intrinsic Conjugation -/

section KreinHilbertAppendixA

section KreinCLMDefs

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- Positive spectral projection `Π⁺(S) = ½(1 + S)` for a bounded involution `S`. -/
noncomputable def projPlusCLM (S : W →L[ℂ] W) : W →L[ℂ] W :=
  (2 : ℂ)⁻¹ • (1 + S)

/-- Negative spectral projection `Π⁻(S) = ½(1 - S)` for a bounded involution `S`. -/
noncomputable def projMinusCLM (S : W →L[ℂ] W) : W →L[ℂ] W :=
  (2 : ℂ)⁻¹ • (1 - S)

/-- Relative rotor `K = S₂ S₁`. -/
def relRotorCLM (S₁ S₂ : W →L[ℂ] W) : W →L[ℂ] W := S₂ * S₁

/-- Relative Cayley transform `(1 - K)(1 + K)⁻¹` with explicit inverse `inv1pK`. -/
def cayleyRotorCLM (S₁ S₂ inv1pK : W →L[ℂ] W) : W →L[ℂ] W :=
  (1 - relRotorCLM S₁ S₂) * inv1pK

/-- Upper angular operator `c = Π₁⁺ ((1 - K)(1 + K)⁻¹) Π₁⁻`. -/
noncomputable def angCCLM (S₁ S₂ inv1pK : W →L[ℂ] W) : W →L[ℂ] W :=
  projPlusCLM S₁ * cayleyRotorCLM S₁ S₂ inv1pK * projMinusCLM S₁

/-- Lower angular operator `d = Π₁⁻ ((1 - K)(1 + K)⁻¹) Π₁⁺`. -/
noncomputable def angDCLM (S₁ S₂ inv1pK : W →L[ℂ] W) : W →L[ℂ] W :=
  projMinusCLM S₁ * cayleyRotorCLM S₁ S₂ inv1pK * projPlusCLM S₁

/-- Maximal uniformly `S₀`-positive subspace predicate (Dereziński–Gaß Definition A.15). -/
def IsMaximalUniformlyPositive (S₀ : W →L[ℂ] W) (Z : Submodule ℂ W) : Prop :=
  (∃ α : ℝ, 0 < α ∧ ∀ v : W, v ∈ Z → α * ‖v‖ ^ 2 ≤ (⟪v, S₀ v⟫_ℂ).re) ∧
  ∀ Z' : Submodule ℂ W, Z ≤ Z' →
    (∃ α' : ℝ, 0 < α' ∧ ∀ v : W, v ∈ Z' → α' * ‖v‖ ^ 2 ≤ (⟪v, S₀ v⟫_ℂ).re) →
    Z' = Z

/-- Particle subspace `Z⁺(S) = ran Π⁺(S)`. -/
noncomputable def ZPlus (S : W →L[ℂ] W) : Submodule ℂ W :=
  LinearMap.range (projPlusCLM S).toLinearMap

/-- Antiparticle subspace `Z⁻(S) = ran Π⁻(S)`. -/
noncomputable def ZMinus (S : W →L[ℂ] W) : Submodule ℂ W :=
  LinearMap.range (projMinusCLM S).toLinearMap

lemma projPlusCLM_add_projMinusCLM (S : W →L[ℂ] W) :
    projPlusCLM S + projMinusCLM S = 1 := by
  unfold projPlusCLM projMinusCLM
  rw [← smul_add]
  have h : (1 + S) + (1 - S) = (2 : ℂ) • (1 : W →L[ℂ] W) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma projPlusCLM_sub_projMinusCLM (S : W →L[ℂ] W) :
    projPlusCLM S - projMinusCLM S = S := by
  unfold projPlusCLM projMinusCLM
  rw [← smul_sub]
  have h : (1 + S) - (1 - S) = (2 : ℂ) • S := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

lemma projPlusCLM_idem {S : W →L[ℂ] W} (hS : S * S = 1) :
    projPlusCLM S * projPlusCLM S = projPlusCLM S := by
  unfold projPlusCLM
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 + S) * (1 + S) = (2 : ℂ) • (1 + S) := by
    rw [two_smul]
    calc (1 + S) * (1 + S) = 1 + 2 * S + S * S := by noncomm_ring
      _ = 1 + 2 * S + 1 := by rw [hS]
      _ = (1 + S) + (1 + S) := by noncomm_ring
  rw [h, smul_smul]
  norm_num

lemma projMinusCLM_idem {S : W →L[ℂ] W} (hS : S * S = 1) :
    projMinusCLM S * projMinusCLM S = projMinusCLM S := by
  unfold projMinusCLM
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 - S) * (1 - S) = (2 : ℂ) • (1 - S) := by
    rw [two_smul]
    calc (1 - S) * (1 - S) = 1 - 2 * S + S * S := by noncomm_ring
      _ = 1 - 2 * S + 1 := by rw [hS]
      _ = (1 - S) + (1 - S) := by noncomm_ring
  rw [h, smul_smul]
  norm_num

lemma projPlusCLM_mul_projMinusCLM {S : W →L[ℂ] W} (hS : S * S = 1) :
    projPlusCLM S * projMinusCLM S = 0 := by
  unfold projPlusCLM projMinusCLM
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 + S) * (1 - S) = 0 := by
    calc (1 + S) * (1 - S) = 1 - S * S := by noncomm_ring
      _ = 0 := by rw [hS, sub_self]
  rw [h, smul_zero]

lemma projMinusCLM_mul_projPlusCLM {S : W →L[ℂ] W} (hS : S * S = 1) :
    projMinusCLM S * projPlusCLM S = 0 := by
  unfold projPlusCLM projMinusCLM
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h : (1 - S) * (1 + S) = 0 := by
    calc (1 - S) * (1 + S) = 1 - S * S := by noncomm_ring
      _ = 0 := by rw [hS, sub_self]
  rw [h, smul_zero]

lemma one_sub_projPlusCLM_eq (S : W →L[ℂ] W) :
    1 - projPlusCLM S = projMinusCLM S := by
  rw [← projPlusCLM_add_projMinusCLM S]
  exact add_sub_cancel_left (projPlusCLM S) (projMinusCLM S)

lemma invS_projPlusCLM_eq (S : W →L[ℂ] W) :
    InfoGeometry.OperatorAlgebra.PeirceSpine.invS (projPlusCLM S) = S := by
  unfold InfoGeometry.OperatorAlgebra.PeirceSpine.invS
  rw [one_sub_projPlusCLM_eq S]
  exact projPlusCLM_sub_projMinusCLM S

end KreinCLMDefs

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Admissible fundamental symmetry predicate on a Hilbert Krein space `(W, S₀)`
with indefinite form `(v | Q w) = ⟪v, S₀ w⟫_ℂ` (Dereziński–Gaß Definitions A.15–A.16). -/
def IsAdmissibleInvolution (S₀ S : W →L[ℂ] W) (α : ℝ) : Prop :=
  S * S = 1 ∧ star S * S₀ * S = S₀ ∧ 0 < α ∧
    ∀ v : W, α * ‖v‖ ^ 2 ≤ (⟪v, (S₀ * S) v⟫_ℂ).re

/-- Non-self-adjoint accretive Lax–Milgram bounded-inverse theorem on a complex Hilbert space:
coercivity `α ‖v‖² ≤ Re ⟪v, M v⟫` (`α > 0`) implies `IsUnit M` without `star M = M`. -/
theorem coercive_isUnit {M : W →L[ℂ] W} {α : ℝ} (hα : 0 < α)
    (hcoerc : ∀ v : W, α * ‖v‖ ^ 2 ≤ (⟪v, M v⟫_ℂ).re) :
    IsUnit M := by
  have hbound : ∀ v : W, α * ‖v‖ ≤ ‖M v‖ := by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have h1 : α * ‖v‖ ^ 2 ≤ ‖⟪v, M v⟫_ℂ‖ :=
        (hcoerc v).trans (Complex.re_le_norm _)
      have h2 : ‖⟪v, M v⟫_ℂ‖ ≤ ‖v‖ * ‖M v‖ := norm_inner_le_norm v (M v)
      nlinarith [h1, h2, hvpos]
  have hinj : Function.Injective M := by
    intro x y hxy
    have h0 : M (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hle : α * ‖x - y‖ ≤ 0 := by
      have := hbound (x - y)
      rw [h0, norm_zero] at this
      exact this
    have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hclosed : IsClosed (Set.range M) := by
    refine IsSeqClosed.isClosed ?_
    intro u y hu hy
    choose x hx using hu
    have hcauchy_u : CauchySeq u := hy.cauchySeq
    have hcauchy_x : CauchySeq x := by
      rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
      intro ε hε
      rcases hcauchy_u (α * ε) (mul_pos hα hε) with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn => ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm] at hdist ⊢
      have hb := hbound (x m - x n)
      rw [map_sub, hx m, hx n] at hb
      nlinarith
    rcases CompleteSpace.complete hcauchy_x with ⟨x₀, hx₀⟩
    have hMx : Tendsto (fun n => M (x n)) atTop (nhds (M x₀)) :=
      (M.continuous.tendsto x₀).comp hx₀
    have huMx : Tendsto u atTop (nhds (M x₀)) := by
      simpa only [hx] using hMx
    exact ⟨x₀, (tendsto_nhds_unique hy huMx).symm⟩
  have hsurj : Function.Surjective M := by
    let K : Submodule ℂ W := LinearMap.range M.toLinearMap
    have hKclosed : IsClosed (K : Set W) := hclosed
    have : CompleteSpace K := hKclosed.completeSpace_coe
    have horth : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro z hz
      have hMz0 : ⟪M z, z⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal K z).mp hz (M z) ⟨z, rfl⟩
      have hzM0 : (⟪z, M z⟫_ℂ).re = 0 := by
        have hconj : ⟪z, M z⟫_ℂ = (starRingEnd ℂ) ⟪M z, z⟫_ℂ :=
          (inner_conj_symm z (M z)).symm
        rw [hconj, hMz0, map_zero, Complex.zero_re]
      have hle : α * ‖z‖ ^ 2 ≤ 0 := by linarith [hcoerc z]
      have hsq : ‖z‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖z‖]
      have hnorm : ‖z‖ = 0 := sq_eq_zero_iff.mp hsq
      exact norm_eq_zero.mp hnorm
    have hKtop : K = ⊤ := by
      rw [← K.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]
    intro y
    have hy : y ∈ K := hKtop.symm ▸ Submodule.mem_top
    exact hy
  let e := LinearEquiv.ofBijective M.toLinearMap ⟨hinj, hsurj⟩
  let Minv : W →L[ℂ] W := e.symm.mkContinuous α⁻¹ fun y => by
    have hb := hbound (e.symm y)
    have he : M (e.symm y) = y := e.apply_symm_apply y
    rw [he] at hb
    have hαinv : 0 < α⁻¹ := inv_pos.mpr hα
    have hmul := mul_le_mul_of_nonneg_left hb hαinv.le
    rw [← mul_assoc, inv_mul_cancel₀ hα.ne', one_mul] at hmul
    exact hmul
  refine ⟨⟨M, Minv, ?_, ?_⟩, rfl⟩
  · ext y
    exact e.apply_symm_apply y
  · ext x
    exact e.symm_apply_apply x

lemma metricOp_selfAdjoint {S₀ S : W →L[ℂ] W} {α : ℝ}
    (hS0star : star S₀ = S₀) (hS : IsAdmissibleInvolution S₀ S α) :
    star (S₀ * S) = S₀ * S := by
  rw [star_mul, hS0star]
  calc star S * S₀ = (star S * S₀) * 1 := (mul_one _).symm
    _ = (star S * S₀) * (S * S) := by rw [hS.1]
    _ = (star S * S₀ * S) * S := (mul_assoc _ _ _).symm
    _ = S₀ * S := by rw [hS.2.1]

lemma metricOp_isUnit {S₀ S : W →L[ℂ] W} {α : ℝ}
    (hS : IsAdmissibleInvolution S₀ S α) :
    IsUnit (S₀ * S) :=
  coercive_isUnit hS.2.2.1 hS.2.2.2

lemma metricOp1_mul_relRotor {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ : ℝ}
    (hS0star : star S₀ = S₀) (hS1 : IsAdmissibleInvolution S₀ S₁ α₁) :
    (S₀ * S₁) * relRotorCLM S₁ S₂ = star S₁ * (S₀ * S₂) * S₁ := by
  unfold relRotorCLM
  have h1 : S₀ * S₁ = star S₁ * S₀ := by
    have := metricOp_selfAdjoint hS0star hS1
    rw [star_mul, hS0star] at this
    exact this.symm
  calc (S₀ * S₁) * (S₂ * S₁) = (star S₁ * S₀) * (S₂ * S₁) := by rw [h1]
    _ = star S₁ * (S₀ * S₂) * S₁ := by noncomm_ring

lemma metricOp1_mul_relRotor_selfAdjoint {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂) :
    star ((S₀ * S₁) * relRotorCLM S₁ S₂) = (S₀ * S₁) * relRotorCLM S₁ S₂ := by
  rw [metricOp1_mul_relRotor hS0star hS1, star_mul, star_mul, star_star,
      metricOp_selfAdjoint hS0star hS2, ← mul_assoc]

/-- **Proposition A.26 (part 1):** `1 + K` is automatically invertible for any two admissible
involutions, proved via non-self-adjoint accretive `coercive_isUnit` (zero `star M = M` needed!). -/
theorem isUnit_one_add_relRotor {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂) :
    IsUnit (1 + relRotorCLM S₁ S₂) := by
  let M : W →L[ℂ] W := (S₀ * S₁) * (1 + relRotorCLM S₁ S₂)
  have hMcoerc : ∀ v : W, α₁ * ‖v‖ ^ 2 ≤ (⟪v, M v⟫_ℂ).re := by
    intro v
    have hsplit : M v = (S₀ * S₁) v + (star S₁ * (S₀ * S₂) * S₁) v := by
      change ((S₀ * S₁) * (1 + relRotorCLM S₁ S₂)) v = _
      rw [mul_add, mul_one, metricOp1_mul_relRotor hS0star hS1]
      rfl
    rw [hsplit, inner_add_right, Complex.add_re]
    have h1 := hS1.2.2.2 v
    have h2 : 0 ≤ (⟪v, (star S₁ * (S₀ * S₂) * S₁) v⟫_ℂ).re := by
      have hinner : ⟪v, (star S₁ * (S₀ * S₂) * S₁) v⟫_ℂ =
          ⟪S₁ v, (S₀ * S₂) (S₁ v)⟫_ℂ := by
        change ⟪v, (star S₁) ((S₀ * S₂) (S₁ v))⟫_ℂ = _
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rw [hinner]
      have hpos2 := hS2.2.2.2 (S₁ v)
      have hnn : 0 ≤ α₂ * ‖S₁ v‖ ^ 2 := mul_nonneg hS2.2.2.1.le (sq_nonneg _)
      exact hnn.trans hpos2
    linarith
  have hMunit : IsUnit M := coercive_isUnit hS1.2.2.1 hMcoerc
  have hG1unit : IsUnit (S₀ * S₁) := metricOp_isUnit hS1
  rcases hG1unit with ⟨uG, huG⟩
  rcases hMunit with ⟨uM, huM⟩
  have heq : 1 + relRotorCLM S₁ S₂ = (↑uG⁻¹ : W →L[ℂ] W) * (↑uM : W →L[ℂ] W) := by
    rw [huM]
    change 1 + relRotorCLM S₁ S₂ = (↑uG⁻¹ : W →L[ℂ] W) * ((S₀ * S₁) * (1 + relRotorCLM S₁ S₂))
    rw [← huG, ← mul_assoc, Units.inv_mul, one_mul]
  rw [heq]
  exact (uG⁻¹.isUnit).mul uM.isUnit

/-- **Proposition A.26 / A.8 (bridged to `KreinTwoInvolutionDomains`):**
`transitionOperator (projPlusCLM S₁) (projPlusCLM S₂)` is automatically a unit! -/
theorem isUnit_transition_of_admissible {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂) :
    IsUnit (transitionOperator (projPlusCLM S₁) (projPlusCLM S₂)) := by
  let twoUnit : (W →L[ℂ] W)ˣ :=
    ⟨(2 : ℂ) • (1 : W →L[ℂ] W), (2 : ℂ)⁻¹ • (1 : W →L[ℂ] W),
      by rw [smul_mul_smul_comm, mul_one]; norm_num,
      by rw [smul_mul_smul_comm, mul_one]; norm_num⟩
  have htwo : (twoUnit : W →L[ℂ] W) = 2 := by
    change (2 : ℂ) • (1 : W →L[ℂ] W) = 2
    rw [two_smul, one_add_one_eq_two]
  have hdom := orderedProduct_isUnit_iff_of_twoUnit
    (projPlusCLM_idem hS1.1) (projPlusCLM_idem hS2.1) twoUnit htwo
  rw [invS_projPlusCLM_eq S₁, invS_projPlusCLM_eq S₂] at hdom
  exact hdom.mp (isUnit_one_add_relRotor hS0star hS1 hS2)

/-- **Proposition A.27 (Krein Complementarity Theorem, bridged to `KreinTwoProjectionAlgebra`):**
For any two admissible involutions `S₁, S₂`, `Z⁺(S₁)` and `Z⁻(S₂)` are complementary. -/
theorem isCompl_ZPlus_ZMinus {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂) :
    IsCompl (ZPlus S₁) (ZMinus S₂) := by
  rcases isUnit_transition_of_admissible hS0star hS1 hS2 with ⟨u, hu⟩
  let toEnd : (W →L[ℂ] W) →+* Module.End ℂ W :=
    { toFun := ContinuousLinearMap.toLinearMap
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let uEnd : (Module.End ℂ W)ˣ := u.map toEnd
  have hP1 : (projPlusCLM S₁).toLinearMap * (projPlusCLM S₁).toLinearMap =
      (projPlusCLM S₁).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (projPlusCLM_idem hS1.1)
  have hP2 : (projPlusCLM S₂).toLinearMap * (projPlusCLM S₂).toLinearMap =
      (projPlusCLM S₂).toLinearMap :=
    congrArg ContinuousLinearMap.toLinearMap (projPlusCLM_idem hS2.1)
  have huEnd : (uEnd : Module.End ℂ W) =
      transitionOperator (projPlusCLM S₁).toLinearMap (projPlusCLM S₂).toLinearMap := by
    change toEnd (u : W →L[ℂ] W) = _
    rw [hu]
    simp only [transitionOperator, map_sub, map_one, map_mul]
    rfl
  have hcomp := isCompl_mixed_ranges hP1 hP2 uEnd huEnd
  have h1m : (1 - (projPlusCLM S₂).toLinearMap) = (projMinusCLM S₂).toLinearMap := by
    have h := congrArg ContinuousLinearMap.toLinearMap (one_sub_projPlusCLM_eq S₂)
    simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using h
  rwa [h1m] at hcomp

/-- **Proposition A.26 (part 2 — exact energy-dissipation identity):**
For `w = (1 + K) u`, `‖w‖₁² - ‖cayleyRotorCLM w‖₁² = 4 Re ⟪S₁ u, (S₀ * S₂) (S₁ u)⟫`. -/
theorem cayley_strict_contraction_energy {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂)
    {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotorCLM S₁ S₂) = 1) (u : W) :
    let w := (1 + relRotorCLM S₁ S₂) u
    (⟪w, (S₀ * S₁) w⟫_ℂ).re -
      (⟪cayleyRotorCLM S₁ S₂ inv1pK w,
        (S₀ * S₁) (cayleyRotorCLM S₁ S₂ inv1pK w)⟫_ℂ).re =
      4 * (⟪S₁ u, (S₀ * S₂) (S₁ u)⟫_ℂ).re := by
  intro w
  have hcay : cayleyRotorCLM S₁ S₂ inv1pK w = (1 - relRotorCLM S₁ S₂) u := by
    change ((1 - relRotorCLM S₁ S₂) * inv1pK * (1 + relRotorCLM S₁ S₂)) u = _
    rw [mul_assoc, hKL, mul_one]
  rw [hcay]
  have hself : star ((S₀ * S₁) * relRotorCLM S₁ S₂) = (S₀ * S₁) * relRotorCLM S₁ S₂ :=
    metricOp1_mul_relRotor_selfAdjoint hS0star hS1 hS2
  have hsym : ⟪relRotorCLM S₁ S₂ u, (S₀ * S₁) u⟫_ℂ =
      ⟪u, ((S₀ * S₁) * relRotorCLM S₁ S₂) u⟫_ℂ := by
    have h1 : ⟪relRotorCLM S₁ S₂ u, (S₀ * S₁) u⟫_ℂ =
        ⟪u, (star (relRotorCLM S₁ S₂) * (S₀ * S₁)) u⟫_ℂ := by
      change ⟪relRotorCLM S₁ S₂ u, (S₀ * S₁) u⟫_ℂ =
        ⟪u, (star (relRotorCLM S₁ S₂)) ((S₀ * S₁) u)⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have h2 : star (relRotorCLM S₁ S₂) * (S₀ * S₁) = (S₀ * S₁) * relRotorCLM S₁ S₂ := by
      calc star (relRotorCLM S₁ S₂) * (S₀ * S₁)
          = star (relRotorCLM S₁ S₂) * star (S₀ * S₁) := by
              rw [metricOp_selfAdjoint hS0star hS1]
        _ = star ((S₀ * S₁) * relRotorCLM S₁ S₂) := (star_mul _ _).symm
        _ = (S₀ * S₁) * relRotorCLM S₁ S₂ := hself
    rw [h1, h2]
  have hcross : ⟪u, ((S₀ * S₁) * relRotorCLM S₁ S₂) u⟫_ℂ =
      ⟪S₁ u, (S₀ * S₂) (S₁ u)⟫_ℂ := by
    rw [metricOp1_mul_relRotor hS0star hS1]
    change ⟪u, (star S₁) ((S₀ * S₂) (S₁ u))⟫_ℂ = _
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hw : w = u + relRotorCLM S₁ S₂ u := rfl
  have hm : (1 - relRotorCLM S₁ S₂) u = u - relRotorCLM S₁ S₂ u := rfl
  rw [hw, hm, map_add, map_sub, inner_add_left, inner_add_right, inner_add_right,
      inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [Complex.add_re, Complex.sub_re]
  have hKu : ⟪u, (S₀ * S₁) (relRotorCLM S₁ S₂ u)⟫_ℂ =
      ⟪u, ((S₀ * S₁) * relRotorCLM S₁ S₂) u⟫_ℂ := rfl
  rw [hKu, hsym, hcross]
  ring

/-- **Proposition A.26 (part 2 — infinite-dimensional UNIFORM strict contraction):**
Proves `∃ δ > 0` independent of `w` such that `‖cayleyRotor w‖₁² ≤ (1 - δ) ‖w‖₁²`. -/
theorem cayley_uniform_strict_contraction {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂)
    {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotorCLM S₁ S₂) = 1)
    (hKR : (1 + relRotorCLM S₁ S₂) * inv1pK = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : W,
      (⟪cayleyRotorCLM S₁ S₂ inv1pK w,
        (S₀ * S₁) (cayleyRotorCLM S₁ S₂ inv1pK w)⟫_ℂ).re ≤
        (1 - δ) * (⟪w, (S₀ * S₁) w⟫_ℂ).re := by
  let C_norm : ℝ := (‖S₀ * S₁‖ + 1) * (‖1 + relRotorCLM S₁ S₂‖ + 1) ^ 2 * (‖S₁‖ + 1) ^ 2
  have hC_pos : 0 < C_norm := by positivity
  refine ⟨4 * α₂ / C_norm, div_pos (by linarith [hS2.2.2.1]) hC_pos, fun w => ?_⟩
  let u := inv1pK w
  have hwu : (1 + relRotorCLM S₁ S₂) u = w := by
    change ((1 + relRotorCLM S₁ S₂) * inv1pK) w = w
    rw [hKR]; rfl
  have hen := cayley_strict_contraction_energy hS0star hS1 hS2 hKL u
  dsimp only at hen
  rw [hwu] at hen
  have hu_eq : u = S₁ (S₁ u) := by
    change u = (S₁ * S₁) u; rw [hS1.1]; rfl
  have hnorm_u : ‖u‖ ≤ (‖S₁‖ + 1) * ‖S₁ u‖ := by
    calc ‖u‖ = ‖S₁ (S₁ u)‖ := by rw [← hu_eq]
      _ ≤ ‖S₁‖ * ‖S₁ u‖ := S₁.le_opNorm (S₁ u)
      _ ≤ (‖S₁‖ + 1) * ‖S₁ u‖ := by nlinarith [norm_nonneg (S₁ u)]
  have hnorm_w : ‖w‖ ≤ (‖1 + relRotorCLM S₁ S₂‖ + 1) * (‖S₁‖ + 1) * ‖S₁ u‖ := by
    calc ‖w‖ = ‖(1 + relRotorCLM S₁ S₂) u‖ := by rw [← hwu]
      _ ≤ ‖1 + relRotorCLM S₁ S₂‖ * ‖u‖ := (1 + relRotorCLM S₁ S₂).le_opNorm u
      _ ≤ (‖1 + relRotorCLM S₁ S₂‖ + 1) * ‖u‖ := by nlinarith [norm_nonneg u]
      _ ≤ (‖1 + relRotorCLM S₁ S₂‖ + 1) * ((‖S₁‖ + 1) * ‖S₁ u‖) :=
            mul_le_mul_of_nonneg_left hnorm_u (by positivity)
      _ = (‖1 + relRotorCLM S₁ S₂‖ + 1) * (‖S₁‖ + 1) * ‖S₁ u‖ := by ring
  have hw1_upper : (⟪w, (S₀ * S₁) w⟫_ℂ).re ≤ C_norm * ‖S₁ u‖ ^ 2 := by
    have h1 : (⟪w, (S₀ * S₁) w⟫_ℂ).re ≤ ‖w‖ * ‖(S₀ * S₁) w‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm w _)
    have h2 : ‖w‖ * ‖(S₀ * S₁) w‖ ≤ (‖S₀ * S₁‖ + 1) * ‖w‖ ^ 2 := by
      have := (S₀ * S₁).le_opNorm w
      nlinarith [norm_nonneg w]
    have h3 : ‖w‖ ^ 2 ≤ ((‖1 + relRotorCLM S₁ S₂‖ + 1) * (‖S₁‖ + 1)) ^ 2 * ‖S₁ u‖ ^ 2 := by
      have hnw := norm_nonneg w
      nlinarith [hnorm_w]
    calc (⟪w, (S₀ * S₁) w⟫_ℂ).re ≤ (‖S₀ * S₁‖ + 1) * ‖w‖ ^ 2 := h1.trans h2
      _ ≤ (‖S₀ * S₁‖ + 1) *
            (((‖1 + relRotorCLM S₁ S₂‖ + 1) * (‖S₁‖ + 1)) ^ 2 * ‖S₁ u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = C_norm * ‖S₁ u‖ ^ 2 := by dsimp [C_norm]; ring
  have hpos2 : 4 * α₂ * ‖S₁ u‖ ^ 2 ≤ 4 * (⟪S₁ u, (S₀ * S₂) (S₁ u)⟫_ℂ).re := by
    linarith [hS2.2.2.2 (S₁ u)]
  have hkey : (4 * α₂ / C_norm) * (⟪w, (S₀ * S₁) w⟫_ℂ).re ≤ 4 * α₂ * ‖S₁ u‖ ^ 2 := by
    have hmul : (4 * α₂ / C_norm) * (⟪w, (S₀ * S₁) w⟫_ℂ).re ≤
        (4 * α₂ / C_norm) * (C_norm * ‖S₁ u‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hw1_upper (div_pos (mul_pos (by norm_num) hS2.2.2.1) hC_pos).le
    have hsimp : (4 * α₂ / C_norm) * (C_norm * ‖S₁ u‖ ^ 2) = 4 * α₂ * ‖S₁ u‖ ^ 2 := by
      field_simp [hC_pos.ne']
    linarith
  linarith [hen, hpos2, hkey]

/-- **Proposition A.26 (part 3):** `c^{*₁} = d` in the `S₁`-inner product `(·|·)₁`. -/
theorem angCCLM_adjoint_eq_angDCLM {S₀ S₁ S₂ : W →L[ℂ] W} {α₁ α₂ : ℝ}
    (hS0star : star S₀ = S₀)
    (hS1 : IsAdmissibleInvolution S₀ S₁ α₁)
    (hS2 : IsAdmissibleInvolution S₀ S₂ α₂)
    {inv1pK : W →L[ℂ] W}
    (hKL : inv1pK * (1 + relRotorCLM S₁ S₂) = 1)
    (hKR : (1 + relRotorCLM S₁ S₂) * inv1pK = 1) (v w : W) :
    ⟪v, (S₀ * S₁) (angCCLM S₁ S₂ inv1pK w)⟫_ℂ =
      ⟪angDCLM S₁ S₂ inv1pK v, (S₀ * S₁) w⟫_ℂ := by
  have hG1star : star (S₀ * S₁) = S₀ * S₁ := metricOp_selfAdjoint hS0star hS1
  have hS1G1 : star S₁ * (S₀ * S₁) = (S₀ * S₁) * S₁ := by
    rw [← mul_assoc, hS1.2.1, mul_assoc, hS1.1, mul_one]
  have hP1pG1 : star (projPlusCLM S₁) * (S₀ * S₁) = (S₀ * S₁) * projPlusCLM S₁ := by
    unfold projPlusCLM
    rw [star_smul, star_add, star_one, smul_mul_assoc, mul_smul_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
    congr 1
    calc (1 + star S₁) * (S₀ * S₁) = S₀ * S₁ + star S₁ * (S₀ * S₁) := by noncomm_ring
      _ = S₀ * S₁ + (S₀ * S₁) * S₁ := by rw [hS1G1]
      _ = (S₀ * S₁) * (1 + S₁) := by noncomm_ring
  have hP1mG1 : star (projMinusCLM S₁) * (S₀ * S₁) = (S₀ * S₁) * projMinusCLM S₁ := by
    unfold projMinusCLM
    rw [star_smul, star_sub, star_one, smul_mul_assoc, mul_smul_comm]
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by norm_num
    rw [h2]
    congr 1
    calc (1 - star S₁) * (S₀ * S₁) = S₀ * S₁ - star S₁ * (S₀ * S₁) := by noncomm_ring
      _ = S₀ * S₁ - (S₀ * S₁) * S₁ := by rw [hS1G1]
      _ = (S₀ * S₁) * (1 - S₁) := by noncomm_ring
  have hKG1 : star (relRotorCLM S₁ S₂) * (S₀ * S₁) = (S₀ * S₁) * relRotorCLM S₁ S₂ := by
    calc star (relRotorCLM S₁ S₂) * (S₀ * S₁)
        = star (relRotorCLM S₁ S₂) * star (S₀ * S₁) := by rw [hG1star]
      _ = star ((S₀ * S₁) * relRotorCLM S₁ S₂) := (star_mul _ _).symm
      _ = (S₀ * S₁) * relRotorCLM S₁ S₂ := metricOp1_mul_relRotor_selfAdjoint hS0star hS1 hS2
  have hinvG1 : star inv1pK * (S₀ * S₁) = (S₀ * S₁) * inv1pK := by
    have hstarKR : star inv1pK * (1 + star (relRotorCLM S₁ S₂)) = 1 := by
      have := congrArg star hKR
      simpa [star_mul, star_add, star_one] using this
    calc star inv1pK * (S₀ * S₁)
        = star inv1pK * (S₀ * S₁) * ((1 + relRotorCLM S₁ S₂) * inv1pK) := by rw [hKR, mul_one]
      _ = star inv1pK * ((S₀ * S₁) + (S₀ * S₁) * relRotorCLM S₁ S₂) * inv1pK := by
            noncomm_ring
      _ = star inv1pK * ((S₀ * S₁) + star (relRotorCLM S₁ S₂) * (S₀ * S₁)) * inv1pK := by
            rw [hKG1]
      _ = (star inv1pK * (1 + star (relRotorCLM S₁ S₂))) * (S₀ * S₁) * inv1pK := by
            noncomm_ring
      _ = (S₀ * S₁) * inv1pK := by rw [hstarKR, one_mul]
  have hcayG1 : star (cayleyRotorCLM S₁ S₂ inv1pK) * (S₀ * S₁) =
      (S₀ * S₁) * cayleyRotorCLM S₁ S₂ inv1pK := by
    unfold cayleyRotorCLM
    have hcomm : inv1pK * (1 - relRotorCLM S₁ S₂) = (1 - relRotorCLM S₁ S₂) * inv1pK := by
      calc inv1pK * (1 - relRotorCLM S₁ S₂)
          = inv1pK * (1 - relRotorCLM S₁ S₂) * ((1 + relRotorCLM S₁ S₂) * inv1pK) := by
              rw [hKR, mul_one]
        _ = (inv1pK * (1 + relRotorCLM S₁ S₂)) * (1 - relRotorCLM S₁ S₂) * inv1pK := by
              noncomm_ring
        _ = (1 - relRotorCLM S₁ S₂) * inv1pK := by rw [hKL, one_mul]
    rw [star_mul, star_sub, star_one]
    calc star inv1pK * (1 - star (relRotorCLM S₁ S₂)) * (S₀ * S₁)
        = star inv1pK * ((S₀ * S₁) - star (relRotorCLM S₁ S₂) * (S₀ * S₁)) := by noncomm_ring
      _ = star inv1pK * (S₀ * S₁) * (1 - relRotorCLM S₁ S₂) := by rw [hKG1]; noncomm_ring
      _ = (S₀ * S₁) * (inv1pK * (1 - relRotorCLM S₁ S₂)) := by rw [hinvG1, mul_assoc]
      _ = (S₀ * S₁) * ((1 - relRotorCLM S₁ S₂) * inv1pK) := by rw [hcomm]
  have hCD : star (angDCLM S₁ S₂ inv1pK) * (S₀ * S₁) =
      (S₀ * S₁) * angCCLM S₁ S₂ inv1pK := by
    unfold angDCLM angCCLM
    rw [star_mul, star_mul]
    calc star (projPlusCLM S₁) * star (cayleyRotorCLM S₁ S₂ inv1pK) *
            star (projMinusCLM S₁) * (S₀ * S₁)
        = star (projPlusCLM S₁) * star (cayleyRotorCLM S₁ S₂ inv1pK) *
            (star (projMinusCLM S₁) * (S₀ * S₁)) := by noncomm_ring
      _ = star (projPlusCLM S₁) * (star (cayleyRotorCLM S₁ S₂ inv1pK) * (S₀ * S₁)) *
            projMinusCLM S₁ := by rw [hP1mG1]; noncomm_ring
      _ = (star (projPlusCLM S₁) * (S₀ * S₁)) * cayleyRotorCLM S₁ S₂ inv1pK *
            projMinusCLM S₁ := by rw [hcayG1]; noncomm_ring
      _ = (S₀ * S₁) * (projPlusCLM S₁ * cayleyRotorCLM S₁ S₂ inv1pK *
            projMinusCLM S₁) := by rw [hP1pG1]; noncomm_ring
  calc ⟪v, (S₀ * S₁) (angCCLM S₁ S₂ inv1pK w)⟫_ℂ
      = ⟪v, ((S₀ * S₁) * angCCLM S₁ S₂ inv1pK) w⟫_ℂ := rfl
    _ = ⟪v, (star (angDCLM S₁ S₂ inv1pK) * (S₀ * S₁)) w⟫_ℂ := by rw [← hCD]
    _ = ⟪angDCLM S₁ S₂ inv1pK v, (S₀ * S₁) w⟫_ℂ := by
          change ⟪v, (star (angDCLM S₁ S₂ inv1pK)) ((S₀ * S₁) w)⟫_ℂ = _
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- **Proposition A.24 (Direction 1):** Every admissible involution `S` defines a maximal
uniformly `S₀`-positive subspace `Z⁺(S)`. -/
theorem maximalUniformlyPositive_of_admissible {S₀ S : W →L[ℂ] W} {α : ℝ}
    (hS0star : star S₀ = S₀) (hS : IsAdmissibleInvolution S₀ S α) :
    IsMaximalUniformlyPositive S₀ (ZPlus S) := by
  have hS0S_star : star (S₀ * S) = S₀ * S := metricOp_selfAdjoint hS0star hS
  have hS_ker : ∀ u : W, S (projPlusCLM S u) = projPlusCLM S u := by
    intro u
    change (S * projPlusCLM S) u = projPlusCLM S u
    have hop : S * projPlusCLM S = projPlusCLM S := by
      unfold projPlusCLM
      rw [mul_smul_comm]
      congr 1
      rw [mul_add, mul_one, hS.1, add_comm]
    exact congrArg (fun T : W →L[ℂ] W => T u) hop
  have hS_neg : ∀ w : W, S (projMinusCLM S w) = -(projMinusCLM S w) := by
    intro w
    change (S * projMinusCLM S) w = -(projMinusCLM S w)
    have hop : S * projMinusCLM S = -projMinusCLM S := by
      unfold projMinusCLM
      rw [mul_smul_comm, ← smul_neg]
      congr 1
      rw [mul_sub, mul_one, hS.1, neg_sub]
    exact congrArg (fun T : W →L[ℂ] W => T w) hop
  refine ⟨⟨α, hS.2.2.1, ?_⟩, ?_⟩
  · rintro v ⟨u, rfl⟩
    have hv := hS.2.2.2 (projPlusCLM S u)
    have hSv : (S₀ * S) (projPlusCLM S u) = S₀ (projPlusCLM S u) := by
      change S₀ (S (projPlusCLM S u)) = _
      rw [hS_ker u]
    rwa [hSv] at hv
  · intro Z' hZZ' ⟨α', hα', hpos'⟩
    refine le_antisymm (fun z hz => ?_) hZZ'
    have hsplit : projPlusCLM S z + projMinusCLM S z = z := by
      have h := congrArg (fun T : W →L[ℂ] W => T z) (projPlusCLM_add_projMinusCLM S)
      exact h
    let z_minus := projMinusCLM S z
    have hz_minus_mem : z_minus ∈ Z' := by
      have hz_plus_mem : projPlusCLM S z ∈ Z' := hZZ' ⟨z, rfl⟩
      have heq : z_minus = z - projPlusCLM S z := by
        dsimp [z_minus]; exact eq_sub_of_add_eq' hsplit
      rw [heq]
      exact Z'.sub_mem hz hz_plus_mem
    have hpos_z_minus : α' * ‖z_minus‖ ^ 2 ≤ (⟪z_minus, S₀ z_minus⟫_ℂ).re :=
      hpos' z_minus hz_minus_mem
    have hneg_z_minus : α * ‖z_minus‖ ^ 2 ≤ -(⟪z_minus, S₀ z_minus⟫_ℂ).re := by
      have hv := hS.2.2.2 z_minus
      have hSz : (S₀ * S) z_minus = -S₀ z_minus := by
        change S₀ (S (projMinusCLM S z)) = -S₀ z_minus
        rw [hS_neg z, map_neg]
      rw [hSz, inner_neg_right, Complex.neg_re] at hv
      exact hv
    have hsum : (α' + α) * ‖z_minus‖ ^ 2 ≤ 0 := by linarith [hpos_z_minus, hneg_z_minus]
    have hpos_sum : 0 < α' + α := add_pos hα' hS.2.2.1
    have hsq_le : ‖z_minus‖ ^ 2 ≤ 0 := by nlinarith
    have hsq : ‖z_minus‖ ^ 2 = 0 := le_antisymm hsq_le (sq_nonneg _)
    have hzero : ‖z_minus‖ = 0 := sq_eq_zero_iff.mp hsq
    have hz_minus0 : z_minus = 0 := norm_eq_zero.mp hzero
    have hz_eq : z = projPlusCLM S z := by
      have : z_minus = 0 := hz_minus0
      dsimp [z_minus] at this
      calc z = projPlusCLM S z + projMinusCLM S z := hsplit.symm
        _ = projPlusCLM S z + 0 := by rw [this]
        _ = projPlusCLM S z := add_zero _
    rw [hz_eq]
    exact ⟨z, rfl⟩

private lemma psd_cauchy_schwarz {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {M : W →L[ℂ] W} (hM_star : star M = M)
    (hM_nonneg : ∀ w : W, 0 ≤ (⟪w, M w⟫_ℂ).re) (w : W) :
    ‖M w‖ ^ 2 ≤ (‖M‖ + 1) * (⟪w, M w⟫_ℂ).re := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (⟪w, M w⟫_ℂ).re - 2 * t * ‖M w‖ ^ 2 +
      (⟪M w, M (M w)⟫_ℂ).re := by
    intro t
    have hnn := hM_nonneg ((t : ℂ) • w - M w)
    have hsym_M : ⟪w, M (M w)⟫_ℂ = ⟪M w, M w⟫_ℂ := by
      calc ⟪w, M (M w)⟫_ℂ = ⟪w, (star M) (M w)⟫_ℂ := by rw [hM_star]
        _ = ⟪w, (ContinuousLinearMap.adjoint M) (M w)⟫_ℂ := by rw [ContinuousLinearMap.star_eq_adjoint]
        _ = ⟪M w, M w⟫_ℂ := ContinuousLinearMap.adjoint_inner_right M w (M w)
    have hsym_M2 : ⟪M w, M w⟫_ℂ = ((‖M w‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have hrew : ⟪(t : ℂ) • w - M w, M ((t : ℂ) • w - M w)⟫_ℂ =
        ((t ^ 2 : ℝ) : ℂ) * ⟪w, M w⟫_ℂ - ((2 * t : ℝ) : ℂ) * ((‖M w‖ ^ 2 : ℝ) : ℂ) +
          ⟪M w, M (M w)⟫_ℂ := by
      have htconj : (starRingEnd ℂ) (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      have h1 : ⟪(t : ℂ) • w, M (M w)⟫_ℂ = (t : ℂ) * ((‖M w‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_smul_left, htconj, hsym_M, hsym_M2]
      have h2 : ⟪M w, M ((t : ℂ) • w)⟫_ℂ = (t : ℂ) * ((‖M w‖ ^ 2 : ℝ) : ℂ) := by
        rw [map_smul, inner_smul_right, hsym_M2]
      have h3 : ⟪(t : ℂ) • w, M ((t : ℂ) • w)⟫_ℂ = ((t ^ 2 : ℝ) : ℂ) * ⟪w, M w⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right, htconj, ← mul_assoc]
        push_cast; ring
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, h1, h2, h3]
      push_cast; ring
    rw [hrew] at hnn
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hnn
    exact hnn
  have hMMw : (⟪M w, M (M w)⟫_ℂ).re ≤ (‖M‖ + 1) * ‖M w‖ ^ 2 := by
    have h1 : (⟪M w, M (M w)⟫_ℂ).re ≤ ‖M w‖ * ‖M (M w)‖ :=
      (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    have h2 := M.le_opNorm (M w)
    nlinarith [norm_nonneg (M w)]
  by_cases hMw : M w = 0
  · rw [hMw, norm_zero, zero_pow two_ne_zero, inner_zero_right, Complex.zero_re, mul_zero]
  · have hMw_pos : 0 < ‖M w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hMw)
    by_cases hwM : (⟪w, M w⟫_ℂ).re = 0
    · have hlin := hquad 1
      rw [hwM, mul_zero, zero_sub] at hlin
      have hlin' := hquad (‖M‖ + 2)
      rw [hwM, mul_zero, zero_sub] at hlin'
      nlinarith
    · have hwM_pos : 0 < (⟪w, M w⟫_ℂ).re := lt_of_le_of_ne (hM_nonneg w) (Ne.symm hwM)
      have hmin := hquad (‖M w‖ ^ 2 / (⟪w, M w⟫_ℂ).re)
      have hd : 0 < (⟪w, M w⟫_ℂ).re := hwM_pos
      have hcalc : (‖M w‖ ^ 2 / (⟪w, M w⟫_ℂ).re) ^ 2 * (⟪w, M w⟫_ℂ).re -
          2 * (‖M w‖ ^ 2 / (⟪w, M w⟫_ℂ).re) * ‖M w‖ ^ 2 =
          -(((‖M w‖ ^ 2) ^ 2) / (⟪w, M w⟫_ℂ).re) := by
        field_simp [hd.ne']
        ring
      rw [hcalc] at hmin
      have hle1 : (‖M w‖ ^ 2) ^ 2 / (⟪w, M w⟫_ℂ).re ≤ (⟪M w, M (M w)⟫_ℂ).re := by linarith
      have hle2 : (‖M w‖ ^ 2) ^ 2 / (⟪w, M w⟫_ℂ).re ≤ (‖M‖ + 1) * ‖M w‖ ^ 2 := hle1.trans hMMw
      rw [div_le_iff₀ hd] at hle2
      nlinarith

private lemma two_smul_sub_one_mul_idem {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {PiOp : W →L[ℂ] W} (hPi : PiOp * PiOp = PiOp) :
    ((2 : ℂ) • PiOp - 1) * PiOp = PiOp ∧
      ((2 : ℂ) • PiOp - 1) * (1 - PiOp) = -(1 - PiOp) := by
  constructor
  · calc ((2 : ℂ) • PiOp - 1) * PiOp
        = (2 : ℂ) • (PiOp * PiOp) - PiOp := by rw [sub_mul, one_mul, smul_mul_assoc]
      _ = (2 : ℂ) • PiOp - (1 : ℂ) • PiOp := by rw [hPi, one_smul]
      _ = ((2 : ℂ) - 1) • PiOp := (sub_smul (2 : ℂ) (1 : ℂ) PiOp).symm
      _ = PiOp := by norm_num
  · calc ((2 : ℂ) • PiOp - 1) * (1 - PiOp)
        = (2 : ℂ) • (PiOp * (1 - PiOp)) - (1 - PiOp) := by
            rw [sub_mul, one_mul, smul_mul_assoc]
      _ = (2 : ℂ) • (PiOp - PiOp * PiOp) - (1 - PiOp) := by rw [mul_sub, mul_one]
      _ = (2 : ℂ) • (0 : W →L[ℂ] W) - (1 - PiOp) := by rw [hPi, sub_self]
      _ = -(1 - PiOp) := by rw [smul_zero, zero_sub]

private lemma admissibleInvolution_of_schur {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [CompleteSpace W]
    {S₀ P Q R A B M : W →L[ℂ] W} {Z_pos : Submodule ℂ W} {α β : ℝ}
    (hS0star : star S₀ = S₀) (hP_idem : P * P = P) (hP_star : star P = P)
    (hP_mem : ∀ v : W, P v ∈ Z_pos) (hP_self : ∀ u ∈ Z_pos, P u = u)
    (hQ_self : ∀ w : W, P (Q w) = 0)
    (hR_P : R * P = R) (hP_R : P * R = R) (hR_star : star R = R)
    (hA_def : A = P * S₀ * P) (hB_def : B = P * S₀ * Q)
    (hRA : R * A = P) (hAR : A * R = P) (hS0_PQ : P + Q = 1)
    (hQ_idem : Q * Q = Q) (hα : 0 < α) (hβ_pos : 0 < β)
    (hZpos : ∀ v ∈ Z_pos, α * ‖v‖ ^ 2 ≤ (⟪v, S₀ v⟫_ℂ).re)
    (hM_eq_z : ∀ w : W, ⟪w, M w⟫_ℂ = -⟪Q w - R (B w), S₀ (Q w - R (B w))⟫_ℂ)
    (hQ_neg_lower : ∀ w : W, β * ‖Q w‖ ^ 2 ≤ (⟪w, M w⟫_ℂ).re) :
    ∃ (S : W →L[ℂ] W) (γ : ℝ),
      IsAdmissibleInvolution S₀ S γ ∧ ZPlus S = Z_pos := by
  let PiOp : W →L[ℂ] W := R * (P * S₀)
  have hPiOp_idem : PiOp * PiOp = PiOp := by
    dsimp [PiOp]
    calc (R * (P * S₀)) * (R * (P * S₀))
        = R * ((P * S₀ * P) * R) * (P * S₀) := by
            rw [mul_assoc R (P * S₀) (R * (P * S₀)), ← mul_assoc (P * S₀) R (P * S₀)]
            nth_rw 2 [← hP_R]
            noncomm_ring
      _ = R * (A * R) * (P * S₀) := by rw [← hA_def]
      _ = R * P * (P * S₀) := by rw [hAR]
      _ = R * (P * S₀) := by rw [hR_P]
  have hP_PiOp : P * PiOp = PiOp := by
    dsimp [PiOp]; rw [← mul_assoc, hP_R]
  have hPiOp_P : PiOp * P = P := by
    dsimp [PiOp]
    calc R * (P * S₀) * P = R * (P * S₀ * P) := by noncomm_ring
      _ = R * A := by rw [← hA_def]
      _ = P := hRA
  let S : W →L[ℂ] W := (2 : ℂ) • PiOp - 1
  have hS_sq : S * S = 1 := by
    dsimp [S]
    rw [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul, hPiOp_idem]
    rw [show (2 : ℂ) * 2 = 4 by norm_num]
    calc (4 : ℂ) • PiOp - (2 : ℂ) • PiOp - ((2 : ℂ) • PiOp - 1)
        = (4 - 2 - 2 : ℂ) • PiOp + 1 := by simp only [sub_smul]; abel
      _ = 1 := by norm_num
  have hS0PiOp_star : star (S₀ * PiOp) = S₀ * PiOp := by
    dsimp [PiOp]
    have h1 : S₀ * (R * (P * S₀)) = (S₀ * P) * R * (P * S₀) := by
      calc S₀ * (R * (P * S₀)) = S₀ * ((P * R) * (P * S₀)) := by rw [hP_R]
        _ = (S₀ * P) * R * (P * S₀) := by noncomm_ring
    rw [h1, star_mul (S₀ * P * R) (P * S₀), star_mul (S₀ * P) R, star_mul S₀ P,
      star_mul P S₀, hS0star, hP_star, hR_star]
    simp only [mul_assoc]
  have hPiOpS0 : star PiOp * S₀ = S₀ * PiOp := by
    have h := hS0PiOp_star
    rw [star_mul, hS0star] at h
    exact h
  have hS_presQ : star S * S₀ * S = S₀ := by
    have hsym : star S * S₀ = S₀ * S := by
      dsimp [S]
      rw [star_sub, star_one, star_smul]
      have h2 : star (2 : ℂ) = 2 := by norm_num
      rw [h2, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hPiOpS0]
    calc star S * S₀ * S = S₀ * (S * S) := by rw [hsym, mul_assoc]
      _ = S₀ := by rw [hS_sq, mul_one]
  have hPiOp_one_sub : ∀ v : W, (1 - PiOp) v = Q ((1 - PiOp) v) - R (B ((1 - PiOp) v)) := by
    intro v
    set w := (1 - PiOp) v
    have hPS0w : P (S₀ w) = 0 := by
      change (P * S₀ * (1 - PiOp)) v = 0
      have hkill : P * S₀ * (1 - PiOp) = 0 := by
        calc P * S₀ * (1 - PiOp)
            = P * S₀ - P * S₀ * (R * (P * S₀)) := by dsimp [PiOp]; rw [mul_sub, mul_one]
          _ = P * S₀ - (P * S₀ * R) * (P * S₀) := by noncomm_ring
          _ = P * S₀ - (P * S₀ * (P * R)) * (P * S₀) := by rw [hP_R]
          _ = P * S₀ - ((P * S₀ * P) * R) * (P * S₀) := by noncomm_ring
          _ = P * S₀ - (A * R) * (P * S₀) := by rw [← hA_def]
          _ = P * S₀ - P * (P * S₀) := by rw [hAR]
          _ = P * S₀ - (P * P) * S₀ := by noncomm_ring
          _ = 0 := by rw [hP_idem, sub_self]
      rw [hkill, zero_apply]
    have hPQw : P w + Q w = w := congrArg (fun T : W →L[ℂ] W => T w) hS0_PQ
    have hABw : A w + B w = P (S₀ w) := by
      have h1 : P (S₀ (P w)) = A w := by
        rw [hA_def]; rfl
      have h2 : P (S₀ (Q w)) = B w := by
        rw [hB_def]; rfl
      rw [← h1, ← h2, ← map_add, ← map_add, hPQw]
    have hP_w : P w = -R (B w) := by
      have hR0 : R (A w + B w) = 0 := by rw [hABw, hPS0w, map_zero]
      rw [map_add] at hR0
      have hRAw : R (A w) = P w := congrArg (fun T : W →L[ℂ] W => T w) hRA
      rw [hRAw] at hR0
      exact eq_neg_of_add_eq_zero_left hR0
    calc w = P w + Q w := hPQw.symm
      _ = -R (B w) + Q w := by rw [hP_w]
      _ = Q w - R (B w) := by rw [add_comm, sub_eq_add_neg]
  have hSPi := two_smul_sub_one_mul_idem hPiOp_idem
  let γ₂ : ℝ := β / (‖R * B‖ + 1) ^ 2
  have hγ₂_pos : 0 < γ₂ := by positivity
  let γ : ℝ := min α γ₂ / 2
  have hγ_pos : 0 < γ := div_pos (lt_min hα hγ₂_pos) (by norm_num)
  refine ⟨S, γ, ⟨hS_sq, hS_presQ, hγ_pos, ?_⟩, ?_⟩
  · intro v
    let v₁ := PiOp v
    let v₂ := (1 - PiOp) v
    have hv_split : v = v₁ + v₂ := by
      dsimp [v₁, v₂]; change v = PiOp v + (v - PiOp v); abel
    have hv₁_mem : v₁ ∈ Z_pos := by
      have h1 : P v₁ = v₁ := congrArg (fun T : W →L[ℂ] W => T v) hP_PiOp
      rw [← h1]; exact hP_mem v₁
    have hSv₁ : S v₁ = v₁ := congrArg (fun T : W →L[ℂ] W => T v) hSPi.1
    have hSv₂ : S v₂ = -v₂ := congrArg (fun T : W →L[ℂ] W => T v) hSPi.2
    have horth12 : ⟪v₁, S₀ v₂⟫_ℂ = 0 := by
      calc ⟪v₁, S₀ v₂⟫_ℂ = ⟪PiOp v, (S₀ * (1 - PiOp)) v⟫_ℂ := rfl
        _ = ⟪v, ((star PiOp) * (S₀ * (1 - PiOp))) v⟫_ℂ := by
              change ⟪PiOp v, (S₀ * (1 - PiOp)) v⟫_ℂ =
                ⟪v, (star PiOp) ((S₀ * (1 - PiOp)) v)⟫_ℂ
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪v, (S₀ * (PiOp * (1 - PiOp))) v⟫_ℂ := by rw [← mul_assoc, hPiOpS0, mul_assoc]
        _ = 0 := by
              have h0 : PiOp * (1 - PiOp) = 0 := by rw [mul_sub, mul_one, hPiOp_idem, sub_self]
              rw [h0, mul_zero, zero_apply, inner_zero_right]
    have horth21 : ⟪v₂, S₀ v₁⟫_ℂ = 0 := by
      have hconj : ⟪v₂, S₀ v₁⟫_ℂ = (starRingEnd ℂ) ⟪S₀ v₁, v₂⟫_ℂ :=
        (inner_conj_symm _ _).symm
      have hS0v1 : ⟪S₀ v₁, v₂⟫_ℂ = 0 := by
        calc ⟪S₀ v₁, v₂⟫_ℂ = ⟪v₁, (star S₀) v₂⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪v₁, S₀ v₂⟫_ℂ := by rw [hS0star]
          _ = 0 := horth12
      rw [hconj, hS0v1, map_zero]
    have hform : (⟪v, (S₀ * S) v⟫_ℂ).re =
        (⟪v₁, S₀ v₁⟫_ℂ).re + (-(⟪v₂, S₀ v₂⟫_ℂ).re) := by
      have hSv : (S₀ * S) v = S₀ v₁ - S₀ v₂ := by
        calc (S₀ * S) v = S₀ (S (v₁ + v₂)) := by rw [← hv_split]; rfl
          _ = S₀ (S v₁ + S v₂) := by rw [map_add]
          _ = S₀ (v₁ - v₂) := by rw [hSv₁, hSv₂, sub_eq_add_neg]
          _ = S₀ v₁ - S₀ v₂ := map_sub S₀ v₁ v₂
      rw [hSv, hv_split, inner_add_left, inner_sub_right, inner_sub_right,
        horth12, horth21, sub_zero, zero_sub]
      simp only [Complex.add_re, Complex.neg_re]
    have hv₁_pos : α * ‖v₁‖ ^ 2 ≤ (⟪v₁, S₀ v₁⟫_ℂ).re := hZpos v₁ hv₁_mem
    have hv₂_neg : γ₂ * ‖v₂‖ ^ 2 ≤ -(⟪v₂, S₀ v₂⟫_ℂ).re := by
      have hMeq : ⟪v₂, M v₂⟫_ℂ = -⟪Q v₂ - R (B v₂), S₀ (Q v₂ - R (B v₂))⟫_ℂ := hM_eq_z v₂
      have hv₂_eq : Q v₂ - R (B v₂) = v₂ := (hPiOp_one_sub v).symm
      rw [hv₂_eq] at hMeq
      have hM_ge : β * ‖Q v₂‖ ^ 2 ≤ -(⟪v₂, S₀ v₂⟫_ℂ).re := by
        have hqn := hQ_neg_lower v₂
        rw [hMeq, Complex.neg_re] at hqn
        exact hqn
      have hP_v₂ : P v₂ = -(R * B) (Q v₂) := by
        have hRB_Q : (R * B) (Q v₂) = R (B v₂) := by
          change R (B (Q v₂)) = R (B v₂)
          have hBQ : B * Q = B := by rw [hB_def, mul_assoc, hQ_idem]
          congr 1
          exact congrArg (fun T : W →L[ℂ] W => T v₂) hBQ
        rw [hRB_Q]
        have hv2_id := hPiOp_one_sub v
        have hP_apply : P v₂ = P (Q v₂ - R (B v₂)) := congrArg P hv2_id
        rw [map_sub, hQ_self] at hP_apply
        have hPR : P (R (B v₂)) = R (B v₂) := congrArg (fun T : W →L[ℂ] W => T (B v₂)) hP_R
        rw [hPR, zero_sub] at hP_apply
        exact hP_apply
      have hnorm_v₂ : ‖v₂‖ ≤ (‖R * B‖ + 1) * ‖Q v₂‖ := by
        have hv2_sum : v₂ = P v₂ + Q v₂ := (congrArg (fun T : W →L[ℂ] W => T v₂) hS0_PQ).symm
        calc ‖v₂‖ = ‖P v₂ + Q v₂‖ := by rw [← hv2_sum]
          _ ≤ ‖P v₂‖ + ‖Q v₂‖ := norm_add_le _ _
          _ = ‖-(R * B) (Q v₂)‖ + ‖Q v₂‖ := by rw [hP_v₂]
          _ = ‖(R * B) (Q v₂)‖ + ‖Q v₂‖ := by rw [norm_neg]
          _ ≤ ‖R * B‖ * ‖Q v₂‖ + ‖Q v₂‖ := by linarith [(R * B).le_opNorm (Q v₂)]
          _ = (‖R * B‖ + 1) * ‖Q v₂‖ := by ring
      have hsq_v₂ : ‖v₂‖ ^ 2 ≤ (‖R * B‖ + 1) ^ 2 * ‖Q v₂‖ ^ 2 := by
        have hnv2 := norm_nonneg v₂
        nlinarith [norm_nonneg (Q v₂)]
      have hγ₂_le : γ₂ * ‖v₂‖ ^ 2 ≤ β * ‖Q v₂‖ ^ 2 := by
        dsimp [γ₂]
        have hden : 0 < (‖R * B‖ + 1) ^ 2 := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        linarith [mul_le_mul_of_nonneg_left hsq_v₂ hβ_pos.le]
      exact hγ₂_le.trans hM_ge
    have hnorm_v : ‖v‖ ^ 2 ≤ 2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2) := by
      have htri : ‖v‖ ≤ ‖v₁‖ + ‖v₂‖ := by rw [hv_split]; exact norm_add_le v₁ v₂
      have hsq : ‖v‖ ^ 2 ≤ (‖v₁‖ + ‖v₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖)]
    have h2γ1 : 2 * γ ≤ α := by dsimp [γ]; linarith [min_le_left α γ₂]
    have h2γ2 : 2 * γ ≤ γ₂ := by dsimp [γ]; linarith [min_le_right α γ₂]
    calc γ * ‖v‖ ^ 2
        ≤ γ * (2 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2)) := mul_le_mul_of_nonneg_left hnorm_v hγ_pos.le
      _ = (2 * γ) * ‖v₁‖ ^ 2 + (2 * γ) * ‖v₂‖ ^ 2 := by ring
      _ ≤ α * ‖v₁‖ ^ 2 + γ₂ * ‖v₂‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_right h2γ1 (sq_nonneg _))
              (mul_le_mul_of_nonneg_right h2γ2 (sq_nonneg _))
      _ ≤ (⟪v₁, S₀ v₁⟫_ℂ).re + (-(⟪v₂, S₀ v₂⟫_ℂ).re) := add_le_add hv₁_pos hv₂_neg
      _ = (⟪v, (S₀ * S) v⟫_ℂ).re := hform.symm
  · have hproj_eq : projPlusCLM S = PiOp := by
      unfold projPlusCLM
      dsimp [S]
      have h2 : (1 : W →L[ℂ] W) + ((2 : ℂ) • PiOp - 1) = (2 : ℂ) • PiOp := by abel
      rw [h2, smul_smul]
      norm_num
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      rw [hproj_eq]
      have hPPiOpw : P (PiOp w) = PiOp w := congrArg (fun T : W →L[ℂ] W => T w) hP_PiOp
      change PiOp w ∈ Z_pos
      rw [← hPPiOpw]
      exact hP_mem (PiOp w)
    · intro hx
      refine ⟨x, ?_⟩
      rw [hproj_eq]
      have hPx : P x = x := hP_self x hx
      have hPiOpPx : PiOp (P x) = P x := congrArg (fun T : W →L[ℂ] W => T x) hPiOp_P
      rw [hPx] at hPiOpPx
      exact hPiOpPx

/-- **Proposition A.24 (Direction 2):** Every closed maximal uniformly `S₀`-positive subspace
`Z_pos` (`[CompleteSpace Z_pos]`) arises as `Z⁺(S)` for an admissible Krein involution `S`. -/
theorem exists_admissibleInvolution_of_maximalUniformlyPositive
    {S₀ : W →L[ℂ] W} (hS0sq : S₀ * S₀ = 1) (hS0star : star S₀ = S₀)
    (Z_pos : Submodule ℂ W) [CompleteSpace Z_pos]
    (hmax : IsMaximalUniformlyPositive S₀ Z_pos) :
    ∃ (S : W →L[ℂ] W) (γ : ℝ),
      IsAdmissibleInvolution S₀ S γ ∧ ZPlus S = Z_pos := by
  rcases hmax with ⟨⟨α, hα, hZpos⟩, hZmax⟩
  let P : W →L[ℂ] W := Z_pos.starProjection
  let Q : W →L[ℂ] W := 1 - P
  have hP_idem : P * P = P := Z_pos.isIdempotentElem_starProjection.eq
  have hP_star : star P = P := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact _root_.isSelfAdjoint_starProjection Z_pos
  have hQ_idem : Q * Q = Q := by
    dsimp [Q]; noncomm_ring [hP_idem]
  have hQ_star : star Q = Q := by
    dsimp [Q]; rw [star_sub, star_one, hP_star]
  have hPQ : P * Q = 0 := by dsimp [Q]; noncomm_ring [hP_idem]
  have hQP : Q * P = 0 := by dsimp [Q]; noncomm_ring [hP_idem]
  have hP_mem : ∀ v : W, P v ∈ Z_pos := fun v => Submodule.starProjection_apply_mem Z_pos v
  have hP_self : ∀ u ∈ Z_pos, P u = u := fun u hu => Submodule.starProjection_eq_self_iff.mpr hu
  have hQ_self : ∀ w : W, P (Q w) = 0 := by
    intro w; change (P * Q) w = 0; rw [hPQ]; rfl
  -- Restrict `P * S₀ * P` to `Z_pos →L[ℂ] Z_pos` and invert via `coercive_isUnit`.
  let Az : Z_pos →L[ℂ] Z_pos := (Z_pos.orthogonalProjectionOnto).comp (S₀.comp Z_pos.subtypeL)
  have hAz_coerc : ∀ u : Z_pos, α * ‖u‖ ^ 2 ≤ (⟪u, Az u⟫_ℂ).re := by
    intro u
    have h1 : ⟪u, Az u⟫_ℂ = ⟪(u : W), S₀ (u : W)⟫_ℂ := by
      have hproj : (Z_pos.orthogonalProjectionOnto (S₀ (u : W)) : W) = P (S₀ (u : W)) := rfl
      change ⟪(u : W), (Z_pos.orthogonalProjectionOnto (S₀ (u : W)) : W)⟫_ℂ = _
      rw [hproj, show (u : W) = P (u : W) from (hP_self (u : W) u.2).symm]
      calc ⟪P (u : W), P (S₀ (P (u : W)))⟫_ℂ
          = ⟪(star P * P) (u : W), S₀ (P (u : W))⟫_ℂ := by
              change ⟪P (u : W), P (S₀ (P (u : W)))⟫_ℂ = ⟪(star P) (P (u : W)), S₀ (P (u : W))⟫_ℂ
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪P (u : W), S₀ (P (u : W))⟫_ℂ := by rw [hP_star, hP_idem]
    rw [h1]
    exact hZpos (u : W) u.2
  rcases coercive_isUnit hα hAz_coerc with ⟨uAz, huAz⟩
  let R : W →L[ℂ] W :=
    (Z_pos.subtypeL).comp ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos).comp Z_pos.orthogonalProjectionOnto)
  have hR_mem : ∀ v : W, R v ∈ Z_pos := fun v => Subtype.prop _
  have hR_P : R * P = R := by
    ext v
    change R (P v) = R v
    dsimp [R]
    congr 2
    apply Subtype.ext
    change P (P v) = P v
    exact congrArg (fun T : W →L[ℂ] W => T v) hP_idem
  have hP_R : P * R = R := by
    ext v
    change P (R v) = R v
    exact hP_self (R v) (hR_mem v)
  have hR_star : star R = R := by
    have hAz_star : star Az = Az := by
      rw [ContinuousLinearMap.star_eq_adjoint]
      symm
      rw [ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      change ⟪(Az x : W), (y : W)⟫_ℂ = ⟪(x : W), (Az y : W)⟫_ℂ
      have hx : P (x : W) = (x : W) := hP_self (x : W) x.2
      have hy : P (y : W) = (y : W) := hP_self (y : W) y.2
      change ⟪P (S₀ (x : W)), (y : W)⟫_ℂ = ⟪(x : W), P (S₀ (y : W))⟫_ℂ
      calc ⟪P (S₀ (x : W)), (y : W)⟫_ℂ
          = ⟪S₀ (x : W), (star P) (y : W)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪S₀ (x : W), (y : W)⟫_ℂ := by rw [hP_star, hy]
        _ = ⟪(x : W), (star S₀) (y : W)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪(x : W), S₀ (y : W)⟫_ℂ := by rw [hS0star]
        _ = ⟪(star P) (x : W), S₀ (y : W)⟫_ℂ := by rw [hP_star, hx]
        _ = ⟪(x : W), P (S₀ (y : W))⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    have hRinv_star : star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) = (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) := by
      have hL : (star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)) * Az = 1 := by
        have := congrArg star (Units.mul_inv uAz)
        rw [star_mul, star_one, huAz, hAz_star] at this
        exact this
      calc star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)
          = star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) * (Az * (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)) := by
              rw [← huAz, Units.mul_inv, mul_one]
        _ = (star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) * Az) * (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) := by rw [mul_assoc]
        _ = (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) := by rw [hL, one_mul]
    rw [ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    change ⟪((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x) : W), y⟫_ℂ =
      ⟪x, ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y) : W)⟫_ℂ
    have hinner1 : ⟪((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x) : W), y⟫_ℂ =
        ⟪(↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x),
          Z_pos.orthogonalProjectionOnto y⟫_ℂ := by
      calc ⟪((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x) : W), y⟫_ℂ
          = ⟪P (((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x) : W)), y⟫_ℂ := by
              rw [hP_self _ (Subtype.prop _)]
        _ = ⟪((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x) : W),
              (star P) y⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪(↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x),
              Z_pos.orthogonalProjectionOnto y⟫_ℂ := by
              rw [hP_star]; rfl
    have hinner2 : ⟪x, ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y) : W)⟫_ℂ =
        ⟪Z_pos.orthogonalProjectionOnto x,
          (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y)⟫_ℂ := by
      calc ⟪x, ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y) : W)⟫_ℂ
          = ⟪x, P (((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y) : W))⟫_ℂ := by
              rw [hP_self _ (Subtype.prop _)]
        _ = ⟪(star P) x,
              ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y) : W)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_left]
        _ = ⟪Z_pos.orthogonalProjectionOnto x,
              (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y)⟫_ℂ := by
              rw [hP_star]; rfl
    rw [hinner1, hinner2]
    calc ⟪(↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto x),
            Z_pos.orthogonalProjectionOnto y⟫_ℂ
        = ⟪Z_pos.orthogonalProjectionOnto x,
            (star (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)) (Z_pos.orthogonalProjectionOnto y)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪Z_pos.orthogonalProjectionOnto x,
            (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto y)⟫_ℂ := by rw [hRinv_star]
  let A : W →L[ℂ] W := P * S₀ * P
  let B : W →L[ℂ] W := P * S₀ * Q
  let D : W →L[ℂ] W := Q * S₀ * Q
  have hRA : R * A = P := by
    ext v
    have hcomp : ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) * Az) (Z_pos.orthogonalProjectionOnto v) =
        Z_pos.orthogonalProjectionOnto v := by
      rw [← huAz, Units.inv_mul]; rfl
    have hL : (R * A) v =
        ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Az (Z_pos.orthogonalProjectionOnto v)) : W) := by
      have hproj : Z_pos.orthogonalProjectionOnto (P (S₀ (P v))) =
          Az (Z_pos.orthogonalProjectionOnto v) := by
        apply Subtype.ext
        have hcoe : ∀ w : W, (Z_pos.orthogonalProjectionOnto w : W) = P w := fun _ => rfl
        have hAz_coe : ∀ u : Z_pos, (Az u : W) = P (S₀ (u : W)) := fun _ => rfl
        rw [hcoe, hAz_coe, hcoe]
        change (P * P) (S₀ (P v)) = P (S₀ (P v))
        rw [hP_idem]
      change ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)
        (Z_pos.orthogonalProjectionOnto (P (S₀ (P v)))) : W) = _
      rw [hproj]
    rw [hL]
    exact congrArg Subtype.val hcomp
  have hAR : A * R = P := by
    ext v
    have hcomp : (Az * (↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos)) (Z_pos.orthogonalProjectionOnto v) =
        Z_pos.orthogonalProjectionOnto v := by
      rw [← huAz, Units.mul_inv]; rfl
    have h1 : (A * R) v =
        (Az ((↑uAz⁻¹ : Z_pos →L[ℂ] Z_pos) (Z_pos.orthogonalProjectionOnto v)) : W) := by
      have hPRv : P (R v) = R v := congrArg (fun T : W →L[ℂ] W => T v) hP_R
      change P (S₀ (P (R v))) = P (S₀ (R v))
      rw [hPRv]
    rw [h1]
    exact congrArg Subtype.val hcomp
  -- Algebraic block identities from `S₀² = 1`: `A B = -B D`, `B^* B + D² = Q`.
  have hS0_PQ : P + Q = 1 := by dsimp [Q]; abel
  have hAB_BD : A * B + B * D = 0 := by
    calc A * B + B * D
        = P * S₀ * (P * P) * S₀ * Q + P * S₀ * (Q * Q) * S₀ * Q := by
            dsimp [A, B, D]; noncomm_ring
      _ = P * S₀ * (P + Q) * S₀ * Q := by rw [hP_idem, hQ_idem]; noncomm_ring
      _ = P * (S₀ * S₀) * Q := by rw [hS0_PQ, mul_one]; noncomm_ring
      _ = 0 := by rw [hS0sq, mul_one, hPQ]
  have hBB_DD : star B * B + D * D = Q := by
    have hBs : star B = Q * S₀ * P := by
      dsimp [B]; rw [star_mul, star_mul, hQ_star, hS0star, hP_star, mul_assoc]
    calc star B * B + D * D
        = Q * S₀ * (P * P) * S₀ * Q + Q * S₀ * (Q * Q) * S₀ * Q := by
            rw [hBs]; dsimp [B, D]; noncomm_ring
      _ = Q * S₀ * (P + Q) * S₀ * Q := by rw [hP_idem, hQ_idem]; noncomm_ring
      _ = Q * (S₀ * S₀) * Q := by rw [hS0_PQ, mul_one]; noncomm_ring
      _ = Q := by rw [hS0sq, mul_one, hQ_idem]
  have hRBD : R * B * D = -B := by
    have h1 : B * D = -(A * B) := eq_neg_of_add_eq_zero_right hAB_BD
    calc R * B * D = R * (B * D) := mul_assoc _ _ _
      _ = R * (-(A * B)) := by rw [h1]
      _ = -((R * A) * B) := by noncomm_ring
      _ = -(P * B) := by rw [hRA]
      _ = -B := by
            dsimp [B]
            rw [← mul_assoc P (P * S₀) Q, ← mul_assoc P P S₀, hP_idem]
  -- Define `M := -(D - star B * R * B)` on `W`; then `M * (-D) = Q` and `(-D) * M = Q`.
  let M : W →L[ℂ] W := star B * R * B - D
  have hM_D : (-D) * M = Q := by
    have hBs : star B = Q * S₀ * P := by
      dsimp [B]; rw [star_mul, star_mul, hQ_star, hS0star, hP_star, mul_assoc]
    have hDBR : D * star B * R = -star B := by
      have hDs : star D = D := by
        dsimp [D]; rw [star_mul, star_mul, hQ_star, hS0star, mul_assoc]
      have h2 : star (R * B * D) = -star B := by rw [hRBD, star_neg]
      rw [mul_assoc R B D, star_mul, star_mul, hDs, hR_star] at h2
      exact h2
    calc (-D) * (star B * R * B - D)
        = -(D * star B * R) * B + D * D := by noncomm_ring
      _ = -(-star B) * B + D * D := by rw [hDBR]
      _ = star B * B + D * D := by noncomm_ring
      _ = Q := hBB_DD
  have hM_star : star M = M := by
    have hDs : star D = D := by
      dsimp [D]; rw [star_mul, star_mul, hQ_star, hS0star, mul_assoc]
    calc star M = star (star B * R * B) - star D := by dsimp [M]; exact star_sub _ _
      _ = star B * (star R * star (star B)) - star D := by
            rw [star_mul (star B * R) B, star_mul (star B) R]
      _ = M := by dsimp [M]; rw [hR_star, star_star, hDs, mul_assoc]
  have hM_Q : Q * M = M := by
    have hQB : Q * star B = star B := by
      dsimp [B]
      rw [star_mul, star_mul, hQ_star, hS0star, hP_star]
      calc Q * (Q * (S₀ * P)) = (Q * Q) * (S₀ * P) := by noncomm_ring
        _ = Q * (S₀ * P) := by rw [hQ_idem]
    have hQD : Q * D = D := by
      dsimp [D]
      calc Q * (Q * S₀ * Q) = (Q * Q) * S₀ * Q := by noncomm_ring
        _ = Q * S₀ * Q := by rw [hQ_idem]
    calc Q * M = (Q * star B) * R * B - Q * D := by dsimp [M]; noncomm_ring
      _ = M := by dsimp [M]; rw [hQB, hQD]
  have hM_Q_right : M * Q = M := by
    have h := congrArg star hM_Q
    simpa [star_mul, hM_star, hQ_star] using h
  -- Maximality of `Z₊` forces `(⟪z, S₀ z⟫).re ≤ 0` for all `z ∈ ker (P * S₀)`.
  have hker_nonpos : ∀ z : W, P (S₀ z) = 0 → (⟪z, S₀ z⟫_ℂ).re ≤ 0 := by
    intro z hz
    by_contra hpos_lt
    push Not at hpos_lt
    let δ : ℝ := (⟪z, S₀ z⟫_ℂ).re / (‖z‖ ^ 2 + 1)
    have hδ : 0 < δ := div_pos hpos_lt (by positivity)
    let γ₀ : ℝ := min α δ / 2
    have hγ₀ : 0 < γ₀ := by positivity
    let Z' : Submodule ℂ W := Z_pos ⊔ (ℂ ∙ z)
    have hZ'_pos : ∀ v ∈ Z', γ₀ * ‖v‖ ^ 2 ≤ (⟪v, S₀ v⟫_ℂ).re := by
      intro v hv
      rcases Submodule.mem_sup.mp hv with ⟨u, hu, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
      have hu_orth : ⟪u, S₀ (c • z)⟫_ℂ = 0 := by
        rw [map_smul, inner_smul_right]
        have h1 : ⟪u, S₀ z⟫_ℂ = 0 := by
          rw [← hP_self u hu]
          calc ⟪P u, S₀ z⟫_ℂ = ⟪u, (star P) (S₀ z)⟫_ℂ := by
                  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪u, P (S₀ z)⟫_ℂ := by rw [hP_star]
            _ = 0 := by rw [hz, inner_zero_right]
        rw [h1, mul_zero]
      have horth_rev : ⟪c • z, S₀ u⟫_ℂ = 0 := by
        have hconj : ⟪c • z, S₀ u⟫_ℂ = (starRingEnd ℂ) ⟪S₀ u, c • z⟫_ℂ :=
          (inner_conj_symm _ _).symm
        have hS0u : ⟪S₀ u, c • z⟫_ℂ = 0 := by
          calc ⟪S₀ u, c • z⟫_ℂ = ⟪u, (star S₀) (c • z)⟫_ℂ := by
                  rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
            _ = ⟪u, S₀ (c • z)⟫_ℂ := by rw [hS0star]
            _ = 0 := hu_orth
        rw [hconj, hS0u, map_zero]
      have hadd : (⟪u + c • z, S₀ (u + c • z)⟫_ℂ).re =
          (⟪u, S₀ u⟫_ℂ).re + ‖c‖ ^ 2 * (⟪z, S₀ z⟫_ℂ).re := by
        rw [map_add, inner_add_left, inner_add_right, inner_add_right,
            hu_orth, horth_rev, add_zero, zero_add]
        have hcz : ⟪c • z, S₀ (c • z)⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) * ⟪z, S₀ z⟫_ℂ := by
          rw [map_smul, inner_smul_left, inner_smul_right]
          have hc : (starRingEnd ℂ) c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [← mul_assoc, hc]
        rw [hcz, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
      have h1 : α * ‖u‖ ^ 2 ≤ (⟪u, S₀ u⟫_ℂ).re := hZpos u hu
      have h2 : δ * ‖c • z‖ ^ 2 ≤ ‖c‖ ^ 2 * (⟪z, S₀ z⟫_ℂ).re := by
        rw [norm_smul, mul_pow]
        have hdz : δ * ‖z‖ ^ 2 ≤ (⟪z, S₀ z⟫_ℂ).re := by
          dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
        nlinarith [sq_nonneg ‖c‖]
      have hnorm_sq : ‖u + c • z‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖c • z‖ ^ 2) := by
        have htri : ‖u + c • z‖ ≤ ‖u‖ + ‖c • z‖ := norm_add_le u (c • z)
        have hsq : ‖u + c • z‖ ^ 2 ≤ (‖u‖ + ‖c • z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖u‖ - ‖c • z‖)]
      have hmin1 : min α δ ≤ α := min_le_left α δ
      have hmin2 : min α δ ≤ δ := min_le_right α δ
      have hbound : γ₀ * ‖u + c • z‖ ^ 2 ≤ min α δ * (‖u‖ ^ 2 + ‖c • z‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hnorm_sq hγ₀.le
        dsimp [γ₀] at hmul ⊢
        linarith
      nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖c • z‖]
    have hZ'_eq : Z' = Z_pos := hZmax Z' le_sup_left ⟨γ₀, hγ₀, hZ'_pos⟩
    have hz_mem : z ∈ Z_pos := hZ'_eq ▸ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
    have hPz : P z = z := hP_self z hz_mem
    have h0 : ⟪z, S₀ z⟫_ℂ = 0 := by
      calc ⟪z, S₀ z⟫_ℂ = ⟪P z, S₀ z⟫_ℂ := by rw [hPz]
        _ = ⟪z, (star P) (S₀ z)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = ⟪z, P (S₀ z)⟫_ℂ := by rw [hP_star]
        _ = 0 := by rw [hz, inner_zero_right]
    rw [h0, Complex.zero_re] at hpos_lt
    exact lt_irrefl 0 hpos_lt
  -- Connect `⟪w, M w⟫` to `-⟪z, S₀ z⟫` for `z = Q w - R (B w) ∈ ker (P * S₀)`.
  have hM_eq_z : ∀ w : W,
      let z := Q w - R (B w)
      P (S₀ z) = 0 ∧ ⟪w, M w⟫_ℂ = -⟪z, S₀ z⟫_ℂ := by
    intro w
    let z := Q w - R (B w)
    have hz_ker : P (S₀ z) = 0 := by
      dsimp [z]
      have h1 : P (S₀ (Q w)) = B w := rfl
      have h2 : P (S₀ (R (B w))) = A (R (B w)) := by
        have hPR : P (R (B w)) = R (B w) := congrArg (fun T : W →L[ℂ] W => T (B w)) hP_R
        change P (S₀ (R (B w))) = P (S₀ (P (R (B w))))
        rw [hPR]
      rw [map_sub, map_sub, h1, h2]
      have hARB : A (R (B w)) = P (B w) := congrArg (fun T : W →L[ℂ] W => T (B w)) hAR
      have hPB : P (B w) = B w := by
        change (P * B) w = B w
        dsimp [B]; rw [← mul_assoc, ← mul_assoc, hP_idem]
      rw [hARB, hPB, sub_self]
    refine ⟨hz_ker, ?_⟩
    have hSz_orth : ⟪R (B w), S₀ z⟫_ℂ = 0 := by
      have hPR : P (R (B w)) = R (B w) := congrArg (fun T : W →L[ℂ] W => T (B w)) hP_R
      calc ⟪R (B w), S₀ z⟫_ℂ = ⟪P (R (B w)), S₀ z⟫_ℂ := by rw [hPR]
        _ = ⟪R (B w), (star P) (S₀ z)⟫_ℂ := by
            rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
        _ = 0 := by rw [hP_star, hz_ker, inner_zero_right]
    have hQ_S0z : ⟪Q w, S₀ z⟫_ℂ = -⟪w, M w⟫_ℂ := by
      have h1 : ⟪Q w, S₀ (Q w)⟫_ℂ = ⟪w, D w⟫_ℂ := by
        calc ⟪Q w, S₀ (Q w)⟫_ℂ = ⟪w, (star Q) (S₀ (Q w))⟫_ℂ := by
                rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪w, D w⟫_ℂ := by rw [hQ_star]; rfl
      have h2 : ⟪Q w, S₀ (R (B w))⟫_ℂ = ⟪w, (star B * R * B) w⟫_ℂ := by
        have hPR : P (R (B w)) = R (B w) := congrArg (fun T : W →L[ℂ] W => T (B w)) hP_R
        have hBs : star B = Q * S₀ * P := by
          dsimp [B]; rw [star_mul, star_mul, hQ_star, hS0star, hP_star, mul_assoc]
        calc ⟪Q w, S₀ (R (B w))⟫_ℂ
            = ⟪Q w, S₀ (P (R (B w)))⟫_ℂ := by rw [hPR]
          _ = ⟪w, (star Q * S₀ * P * R * B) w⟫_ℂ := by
              change ⟪Q w, (S₀ * P) (R (B w))⟫_ℂ = ⟪w, (star Q) ((S₀ * P) (R (B w)))⟫_ℂ
              rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.adjoint_inner_right]
          _ = ⟪w, (star B * R * B) w⟫_ℂ := by rw [hQ_star, hBs]
      dsimp [z, M]
      rw [map_sub, inner_sub_right, h1, h2, sub_apply, inner_sub_right]
      ring
    calc ⟪w, M w⟫_ℂ = -⟪Q w, S₀ z⟫_ℂ := by rw [hQ_S0z, neg_neg]
      _ = -(⟪Q w, S₀ z⟫_ℂ - ⟪R (B w), S₀ z⟫_ℂ) := by rw [hSz_orth, sub_zero]
      _ = -⟪z, S₀ z⟫_ℂ := by rw [← inner_sub_left]
  -- Hence `M` is positive semidefinite: `0 ≤ (⟪w, M w⟫).re` for all `w`.
  have hM_nonneg : ∀ w : W, 0 ≤ (⟪w, M w⟫_ℂ).re := by
    intro w
    have ⟨hz_ker, hMeq⟩ := hM_eq_z w
    have hnp := hker_nonpos (Q w - R (B w)) hz_ker
    rw [hMeq, Complex.neg_re]
    linarith
  have hM_cs : ∀ w : W, ‖M w‖ ^ 2 ≤ (‖M‖ + 1) * (⟪w, M w⟫_ℂ).re :=
    psd_cauchy_schwarz hM_star hM_nonneg
  -- Uniform negativity lower bound on `ker (P * S₀)` for `z = Q w - R (B w)`.
  let β : ℝ := ((‖D‖ + 1) ^ 2 * (‖M‖ + 1))⁻¹
  have hβ_pos : 0 < β := by positivity
  have hQ_neg_lower : ∀ w : W, β * ‖Q w‖ ^ 2 ≤ (⟪w, M w⟫_ℂ).re := by
    intro w
    have hQw_eq : Q w = (-D) (M w) := by
      have h1 : ((-D) * M) w = Q w := congrArg (fun T : W →L[ℂ] W => T w) hM_D
      exact h1.symm
    have hnorm_Qw : ‖Q w‖ ≤ (‖D‖ + 1) * ‖M w‖ := by
      rw [hQw_eq]
      calc ‖(-D) (M w)‖ = ‖D (M w)‖ := by simp
        _ ≤ ‖D‖ * ‖M w‖ := D.le_opNorm (M w)
        _ ≤ (‖D‖ + 1) * ‖M w‖ := by nlinarith [norm_nonneg (M w)]
    have hsq : ‖Q w‖ ^ 2 ≤ (‖D‖ + 1) ^ 2 * ‖M w‖ ^ 2 := by
      have hnq := norm_nonneg (Q w)
      nlinarith
    have hcs := hM_cs w
    have hcomb : ‖Q w‖ ^ 2 ≤ (‖D‖ + 1) ^ 2 * ((‖M‖ + 1) * (⟪w, M w⟫_ℂ).re) :=
      hsq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    dsimp [β]
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  exact admissibleInvolution_of_schur hS0star hP_idem hP_star hP_mem hP_self hQ_self
    hR_P hP_R hR_star rfl rfl hRA hAR hS0_PQ hQ_idem hα hβ_pos hZpos
    (fun w => (hM_eq_z w).2) hQ_neg_lower

/-- **Intrinsic Krein Conjugation (Dereziński–Gaß Definition A.21 / Eq. A.41):**
An antilinear involution `ε : W →L⋆[ℂ] W` that antipreserves the Krein form
`⟪ε v, S₀ (ε w)⟫_ℂ = -(starRingEnd ℂ) ⟪v, S₀ w⟫_ℂ` (no ambient-norm antiunitarity required!). -/
def IsKreinConjugation (S₀ : W →L[ℂ] W) (ε : W →L⋆[ℂ] W) : Prop :=
  (∀ v : W, ε (ε v) = v) ∧
    ∀ v w : W, ⟪ε v, S₀ (ε w)⟫_ℂ = -(starRingEnd ℂ) ⟪v, S₀ w⟫_ℂ

omit [CompleteSpace W] in
/-- Any antiunitary antilinear involution anticommuting with `S₀` is a Krein conjugation. -/
theorem isKreinConjugation_of_antiunitary {S₀ : W →L[ℂ] W} {ε : W →L⋆[ℂ] W}
    (hinv : ∀ v : W, ε (ε v) = v)
    (hantiunitary : ∀ v w : W, ⟪ε v, ε w⟫_ℂ = ⟪w, v⟫_ℂ)
    (hantiS0 : ∀ v : W, ε (S₀ v) = -S₀ (ε v)) :
    IsKreinConjugation S₀ ε := by
  refine ⟨hinv, fun v w => ?_⟩
  have h1 : S₀ (ε w) = -ε (S₀ w) := by
    have h := hantiS0 w
    calc S₀ (ε w) = -(-S₀ (ε w)) := (neg_neg _).symm
      _ = -ε (S₀ w) := by rw [← h]
  rw [h1, inner_neg_right, hantiunitary, inner_conj_symm]

omit [CompleteSpace W] in
/-- Any antilinear involution anticommuting with `S` swaps `Π⁺(S)` and `Π⁻(S)`. -/
theorem antiReal_swaps_projPlus_projMinus {S : W →L[ℂ] W} {ε : W →L⋆[ℂ] W}
    (hanti : ∀ v : W, ε (S v) = -S (ε v)) (v : W) :
    ε (projPlusCLM S v) = projMinusCLM S (ε v) := by
  unfold projPlusCLM projMinusCLM
  change ε ((2 : ℂ)⁻¹ • (v + S v)) = (2 : ℂ)⁻¹ • (ε v - S (ε v))
  rw [map_smulₛₗ, map_add, hanti v]
  have h2 : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    rw [map_inv₀, map_ofNat]
  rw [h2, sub_eq_add_neg]

omit [CompleteSpace W] in
/-- An anti-real involution maps `Z⁺(S)` bijectively onto `Z⁻(S)`. -/
theorem antiReal_mem_ZPlus_iff_mem_ZMinus {S : W →L[ℂ] W} {ε : W →L⋆[ℂ] W}
    (hinv : ∀ v : W, ε (ε v) = v)
    (hanti : ∀ v : W, ε (S v) = -S (ε v)) (v : W) :
    v ∈ ZPlus S ↔ ε v ∈ ZMinus S := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨ε u, ?_⟩
    exact (antiReal_swaps_projPlus_projMinus hanti u).symm
  · rintro ⟨u, hu⟩
    refine ⟨ε u, ?_⟩
    have h1 := congrArg ε hu
    rw [hinv] at h1
    have h2 : ε (projMinusCLM S u) = projPlusCLM S (ε u) := by
      unfold projPlusCLM projMinusCLM
      change ε ((2 : ℂ)⁻¹ • (u - S u)) = (2 : ℂ)⁻¹ • (ε u + S (ε u))
      rw [map_smulₛₗ, map_sub, hanti u]
      have hhalf : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [map_inv₀, map_ofNat]
      rw [hhalf, sub_neg_eq_add]
    exact h2.symm.trans h1

end KreinHilbertAppendixA

/-! ## Part 2. Diagonal `ℓ²` / Block `ℓ² ⊕ ℓ²` Infrastructure & Unilateral Shift Counterexample (E7) -/

section UnilateralShiftWitness

/-- Concrete separable Hilbert space `ℓ²(ℕ)`. -/
abbrev L2Seq : Type := lp (fun _ : ℕ => ℂ) 2

/-- Direct-sum Hilbert space `ℓ²(ℕ) ⊕ ℓ²(ℕ)`. -/
abbrev L2Pair : Type := WithLp 2 (L2Seq × L2Seq)

private lemma diagL2Seq_memℓp (a : ℕ → ℂ) (C : ℝ) (ha : ∀ n : ℕ, ‖a n‖ ≤ C) (x : L2Seq) :
    Memℓp (fun n : ℕ => a n * x n) 2 := by
  refine memℓp_gen ?_
  have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
  rw [ENNReal.toReal_ofNat] at hx ⊢
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hx.mul_left (C ^ 2))
  simp only [Real.rpow_two, norm_mul]
  have h1 : ‖a n‖ * ‖x n‖ ≤ C * ‖x n‖ := mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
  have h2 : (‖a n‖ * ‖x n‖) ^ 2 ≤ (C * ‖x n‖) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  simpa [mul_pow] using h2

/-- Bounded diagonal multiplication operator `diag(a)` on `ℓ²(ℕ)`. -/
noncomputable def diagL2Seq (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n : ℕ, ‖a n‖ ≤ C) :
    L2Seq →L[ℂ] L2Seq :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => a n * x n, diagL2Seq_memℓp a C ha x⟩
      map_add' := fun x y => by
        ext n
        change a n * (x + y) n =
          ((⟨fun k => a k * x k, diagL2Seq_memℓp a C ha x⟩ : L2Seq) +
           (⟨fun k => a k * y k, diagL2Seq_memℓp a C ha y⟩ : L2Seq)) n
        rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun c x => by
        ext n
        change a n * (c • x) n =
          (c • (⟨fun k => a k * x k, diagL2Seq_memℓp a C ha x⟩ : L2Seq)) n
        rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        ring }
    C
    (fun x => by
      rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
        lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
      have hx := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      rw [ENNReal.toReal_ofNat] at hx
      have hterm : ∀ n : ℕ, ‖a n * x n‖ ^ (2 : ℝ) ≤ C ^ 2 * ‖x n‖ ^ (2 : ℝ) := by
        intro n
        simp only [Real.rpow_two, norm_mul]
        have h1 : ‖a n‖ * ‖x n‖ ≤ C * ‖x n‖ := mul_le_mul_of_nonneg_right (ha n) (norm_nonneg _)
        have h2 : (‖a n‖ * ‖x n‖) ^ 2 ≤ (C * ‖x n‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        simpa [mul_pow] using h2
      have hs_lhs : Summable (fun n : ℕ => ‖a n * x n‖ ^ (2 : ℝ)) := by
        have hs := (diagL2Seq_memℓp a C ha x).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
        simpa [ENNReal.toReal_ofNat] using hs
      have hsum_le : (∑' n : ℕ, ‖a n * x n‖ ^ (2 : ℝ)) ≤ C ^ 2 * ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ) := by
        rw [← tsum_mul_left]
        exact hs_lhs.tsum_le_tsum hterm (hx.mul_left (C ^ 2))
      have hrpow : (∑' n : ℕ, ‖a n * x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤
          (C ^ 2 * ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
        Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) hsum_le (by norm_num)
      have hC_rpow : (C ^ 2) ^ (1 / (2 : ℝ)) = C := by
        rw [← Real.rpow_natCast C 2, ← Real.rpow_mul hC]
        norm_num
      rw [Real.mul_rpow (sq_nonneg C) (tsum_nonneg fun _ => by positivity), hC_rpow] at hrpow
      exact hrpow)

lemma diagL2Seq_apply (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n : ℕ, ‖a n‖ ≤ C)
    (x : L2Seq) (n : ℕ) : (diagL2Seq a C hC ha x) n = a n * x n := rfl

lemma diagL2Seq_norm_le (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n : ℕ, ‖a n‖ ≤ C) :
    ‖diagL2Seq a C hC ha‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

lemma diagL2Seq_mul (a b : ℕ → ℂ) (C₁ C₂ : ℝ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ C₁) (hb : ∀ n : ℕ, ‖b n‖ ≤ C₂) :
    diagL2Seq a C₁ hC₁ ha * diagL2Seq b C₂ hC₂ hb =
      diagL2Seq (fun n => a n * b n) (C₁ * C₂) (mul_nonneg hC₁ hC₂)
        (fun n => (norm_mul_le (a n) (b n)).trans
          (mul_le_mul (ha n) (hb n) (norm_nonneg _) hC₁)) := by
  ext x n
  change (diagL2Seq a C₁ hC₁ ha (diagL2Seq b C₂ hC₂ hb x)) n = _
  rw [diagL2Seq_apply, diagL2Seq_apply, diagL2Seq_apply, mul_assoc]

lemma diagL2Seq_one (C : ℝ) (hC : 1 ≤ C) :
    diagL2Seq (fun _ => (1 : ℂ)) C (by linarith) (fun _ => by simpa using hC) = 1 := by
  ext x n
  simp [diagL2Seq_apply]

lemma diagL2Seq_star (a : ℕ → ℂ) (C : ℝ) (hC : 0 ≤ C) (ha : ∀ n : ℕ, ‖a n‖ ≤ C) :
    star (diagL2Seq a C hC ha) =
      diagL2Seq (fun n => starRingEnd ℂ (a n)) C hC (fun n => by simpa using ha n) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n => ?_
  simp only [diagL2Seq_apply, RCLike.inner_apply, starRingEnd_apply, star_mul', star_star]
  ring

/-- `2 × 2` block continuous linear operator on `L2Pair = WithLp 2 (L2Seq × L2Seq)`. -/
noncomputable def block2Op (T₁₁ T₁₂ T₂₁ T₂₂ : L2Seq →L[ℂ] L2Seq) : L2Pair →L[ℂ] L2Pair :=
  let e : L2Pair ≃L[ℂ] L2Seq × L2Seq := WithLp.prodContinuousLinearEquiv 2 ℂ L2Seq L2Seq
  (e.symm.toContinuousLinearMap).comp
    (((T₁₁.comp (ContinuousLinearMap.fst ℂ L2Seq L2Seq) +
       T₁₂.comp (ContinuousLinearMap.snd ℂ L2Seq L2Seq)).prod
      (T₂₁.comp (ContinuousLinearMap.fst ℂ L2Seq L2Seq) +
       T₂₂.comp (ContinuousLinearMap.snd ℂ L2Seq L2Seq))).comp
     e.toContinuousLinearMap)

lemma block2Op_fst (T₁₁ T₁₂ T₂₁ T₂₂ : L2Seq →L[ℂ] L2Seq) (v : L2Pair) :
    (WithLp.ofLp (block2Op T₁₁ T₁₂ T₂₁ T₂₂ v)).fst =
      T₁₁ (WithLp.ofLp v).fst + T₁₂ (WithLp.ofLp v).snd := rfl

lemma block2Op_snd (T₁₁ T₁₂ T₂₁ T₂₂ : L2Seq →L[ℂ] L2Seq) (v : L2Pair) :
    (WithLp.ofLp (block2Op T₁₁ T₁₂ T₂₁ T₂₂ v)).snd =
      T₂₁ (WithLp.ofLp v).fst + T₂₂ (WithLp.ofLp v).snd := rfl

private lemma l2Pair_ext {u v : L2Pair}
    (hf : ∀ n : ℕ, (WithLp.ofLp u).fst n = (WithLp.ofLp v).fst n)
    (hs : ∀ n : ℕ, (WithLp.ofLp u).snd n = (WithLp.ofLp v).snd n) : u = v := by
  apply (WithLp.ofLp_injective 2)
  ext n
  · exact hf n
  · exact hs n

private lemma l2Seq_single_norm (n : ℕ) : ‖(lp.single 2 n (1 : ℂ) : L2Seq)‖ = 1 := by
  rw [lp.norm_single]
  · simp
  · norm_num

lemma block2Op_one : block2Op (1 : L2Seq →L[ℂ] L2Seq) 0 0 1 = 1 := by
  ext1 v
  refine l2Pair_ext (fun n => ?_) (fun n => ?_)
  · change (block2Op (1 : L2Seq →L[ℂ] L2Seq) 0 0 1 v).ofLp.fst n = (WithLp.ofLp v).fst n
    rw [block2Op_fst]; simp
  · change (block2Op (1 : L2Seq →L[ℂ] L2Seq) 0 0 1 v).ofLp.snd n = (WithLp.ofLp v).snd n
    rw [block2Op_snd]; simp

lemma block2Op_add (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : L2Seq →L[ℂ] L2Seq) :
    block2Op A₁ B₁ C₁ D₁ + block2Op A₂ B₂ C₂ D₂ =
      block2Op (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) := by
  ext1 v
  refine l2Pair_ext (fun n => ?_) (fun n => ?_)
  · change (block2Op A₁ B₁ C₁ D₁ v + block2Op A₂ B₂ C₂ D₂ v).ofLp.fst n =
      (block2Op (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) v).ofLp.fst n
    simp only [WithLp.ofLp_add, Prod.fst_add, lp.coeFn_add, Pi.add_apply, block2Op_fst,
      add_apply]
    ring
  · change (block2Op A₁ B₁ C₁ D₁ v + block2Op A₂ B₂ C₂ D₂ v).ofLp.snd n =
      (block2Op (A₁ + A₂) (B₁ + B₂) (C₁ + C₂) (D₁ + D₂) v).ofLp.snd n
    simp only [WithLp.ofLp_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply, block2Op_snd,
      add_apply]
    ring

lemma block2Op_sub (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : L2Seq →L[ℂ] L2Seq) :
    block2Op A₁ B₁ C₁ D₁ - block2Op A₂ B₂ C₂ D₂ =
      block2Op (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) := by
  ext1 v
  refine l2Pair_ext (fun n => ?_) (fun n => ?_)
  · change (block2Op A₁ B₁ C₁ D₁ v - block2Op A₂ B₂ C₂ D₂ v).ofLp.fst n =
      (block2Op (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) v).ofLp.fst n
    simp only [WithLp.ofLp_sub, Prod.fst_sub, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply,
      Pi.add_apply, block2Op_fst, sub_apply]
    ring
  · change (block2Op A₁ B₁ C₁ D₁ v - block2Op A₂ B₂ C₂ D₂ v).ofLp.snd n =
      (block2Op (A₁ - A₂) (B₁ - B₂) (C₁ - C₂) (D₁ - D₂) v).ofLp.snd n
    simp only [WithLp.ofLp_sub, Prod.snd_sub, lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply,
      Pi.add_apply, block2Op_snd, sub_apply]
    ring

lemma block2Op_mul (A₁ B₁ C₁ D₁ A₂ B₂ C₂ D₂ : L2Seq →L[ℂ] L2Seq) :
    block2Op A₁ B₁ C₁ D₁ * block2Op A₂ B₂ C₂ D₂ =
      block2Op (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) := by
  ext1 v
  refine l2Pair_ext (fun n => ?_) (fun n => ?_)
  · change (block2Op A₁ B₁ C₁ D₁ (block2Op A₂ B₂ C₂ D₂ v)).ofLp.fst n =
      (block2Op (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) v).ofLp.fst n
    simp only [block2Op_fst, block2Op_snd, map_add, lp.coeFn_add, Pi.add_apply, add_apply]
    change (A₁ (A₂ (WithLp.ofLp v).fst)) n + (A₁ (B₂ (WithLp.ofLp v).snd)) n +
        ((B₁ (C₂ (WithLp.ofLp v).fst)) n + (B₁ (D₂ (WithLp.ofLp v).snd)) n) =
      (A₁ (A₂ (WithLp.ofLp v).fst)) n + (B₁ (C₂ (WithLp.ofLp v).fst)) n +
        ((A₁ (B₂ (WithLp.ofLp v).snd)) n + (B₁ (D₂ (WithLp.ofLp v).snd)) n)
    ring
  · change (block2Op A₁ B₁ C₁ D₁ (block2Op A₂ B₂ C₂ D₂ v)).ofLp.snd n =
      (block2Op (A₁ * A₂ + B₁ * C₂) (A₁ * B₂ + B₁ * D₂)
        (C₁ * A₂ + D₁ * C₂) (C₁ * B₂ + D₁ * D₂) v).ofLp.snd n
    simp only [block2Op_fst, block2Op_snd, map_add, lp.coeFn_add, Pi.add_apply, add_apply]
    change (C₁ (A₂ (WithLp.ofLp v).fst)) n + (C₁ (B₂ (WithLp.ofLp v).snd)) n +
        ((D₁ (C₂ (WithLp.ofLp v).fst)) n + (D₁ (D₂ (WithLp.ofLp v).snd)) n) =
      (C₁ (A₂ (WithLp.ofLp v).fst)) n + (D₁ (C₂ (WithLp.ofLp v).fst)) n +
        ((C₁ (B₂ (WithLp.ofLp v).snd)) n + (D₁ (D₂ (WithLp.ofLp v).snd)) n)
    ring

lemma block2Op_star (A B C D : L2Seq →L[ℂ] L2Seq) :
    star (block2Op A B C D) = block2Op (star A) (star C) (star B) (star D) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  simp only [block2Op_fst, block2Op_snd, inner_add_left, inner_add_right,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  ring

/-- Projection `P = diag(1, 0)` on `L2Pair`. -/
noncomputable def P_shift : L2Pair →L[ℂ] L2Pair := block2Op 1 0 0 0

/-- Unilateral-shift block operator `W = diag(0, unilateralShift)` on `L2Pair`. -/
noncomputable def W_shift : L2Pair →L[ℂ] L2Pair := block2Op 0 0 0 unilateralShift

private lemma l2Seq_clm_star_zero : star (0 : L2Seq →L[ℂ] L2Seq) = 0 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp

private lemma l2Seq_clm_star_one : star (1 : L2Seq →L[ℂ] L2Seq) = 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp

theorem P_shift_isStarProjection : IsStarProjection P_shift := by
  refine ⟨?_, ?_⟩
  · change P_shift * P_shift = P_shift
    simp [P_shift, block2Op_mul]
  · change star P_shift = P_shift
    rw [P_shift, block2Op_star, l2Seq_clm_star_one, l2Seq_clm_star_zero]

private lemma leftShift_comp_unilateralShift : leftShift * unilateralShift = 1 := by
  ext x n
  rfl

private lemma unilateralShift_leftShift_single0 :
    unilateralShift (leftShift (lp.single 2 (0 : ℕ) (1 : ℂ))) = 0 := by
  ext n
  cases n with
  | zero => rfl
  | succ k =>
    change (leftShift (lp.single 2 (0 : ℕ) (1 : ℂ))) k = 0
    change (lp.single 2 (0 : ℕ) (1 : ℂ)) (k + 1) = 0
    simp [lp.single_apply]

private lemma fundamental_P_shift : fundamental P_shift = block2Op 1 0 0 (-1) := by
  unfold fundamental InfoGeometry.OperatorAlgebra.PeirceSpine.invS
  rw [P_shift, ← block2Op_one, block2Op_sub, block2Op_sub]
  simp

private lemma star_W_shift : star W_shift = block2Op 0 0 0 leftShift := by
  have hs : star unilateralShift = leftShift := by
    rw [ContinuousLinearMap.star_eq_adjoint, unilateralShift_adjoint]
  change star (block2Op 0 0 0 unilateralShift) = _
  rw [block2Op_star, l2Seq_clm_star_zero, hs]

/-- **E7 Witness (Part A):** `W_shift = diag(0, unilateralShift)` IS left `Z_P`-contractive:
`star W_shift * fundamental P_shift * W_shift ≤ fundamental P_shift`. -/
theorem W_shift_left_ZContractive :
    star W_shift * fundamental P_shift * W_shift ≤ fundamental P_shift := by
  have hfund : fundamental P_shift = block2Op 1 0 0 (-1) := fundamental_P_shift
  have hWstar : star W_shift = block2Op 0 0 0 leftShift := star_W_shift
  have hconj : star W_shift * fundamental P_shift * W_shift = block2Op 0 0 0 (-1) := by
    have hWdef : W_shift = block2Op 0 0 0 unilateralShift := rfl
    have hneg1 : leftShift * (-1 : L2Seq →L[ℂ] L2Seq) * unilateralShift = -1 := by
      have h : ∀ X Y : L2Seq →L[ℂ] L2Seq, X * (-1) * Y = -(X * Y) := by
        intro X Y; ext1 x; simp
      rw [h, leftShift_comp_unilateralShift]
    calc star W_shift * fundamental P_shift * W_shift
        = block2Op 0 0 0 leftShift * block2Op 1 0 0 (-1) * block2Op 0 0 0 unilateralShift := by
            rw [hWstar, hfund, hWdef]
      _ = block2Op 0 0 0 (leftShift * (-1)) * block2Op 0 0 0 unilateralShift := by
            rw [block2Op_mul]
            simp only [mul_zero, zero_mul, add_zero, zero_add]
      _ = block2Op 0 0 0 (leftShift * (-1) * unilateralShift) := by
            rw [block2Op_mul]
            simp only [mul_zero, zero_mul, add_zero, zero_add]
      _ = block2Op 0 0 0 (-1) := by rw [hneg1]
  have hdiff : fundamental P_shift - star W_shift * fundamental P_shift * W_shift =
      star P_shift * P_shift := by
    calc fundamental P_shift - star W_shift * fundamental P_shift * W_shift
        = block2Op 1 0 0 (-1) - block2Op 0 0 0 (-1) := by rw [hconj, hfund]
      _ = P_shift := by rw [block2Op_sub]; simp [P_shift]
      _ = star P_shift * P_shift := by
            rw [P_shift_isStarProjection.isSelfAdjoint, P_shift_isStarProjection.isIdempotentElem]
  apply sub_nonneg.mp
  rw [hdiff]
  exact star_mul_self_nonneg P_shift

/-- **E7 Witness (Part B):** `W_shift` VIOLATES right `Z_P`-contractivity:
`¬ (W_shift * fundamental P_shift * star W_shift ≤ fundamental P_shift)`,
so `¬ BiContractive P_shift W_shift`. -/
theorem W_shift_not_right_ZContractive :
    ¬ (W_shift * fundamental P_shift * star W_shift ≤ fundamental P_shift) := by
  intro hle
  have hnonneg : 0 ≤ fundamental P_shift - W_shift * fundamental P_shift * star W_shift :=
    sub_nonneg.mpr hle
  have hpos := ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg
  let e0 : L2Seq := lp.single 2 (0 : ℕ) (1 : ℂ)
  let v0 : L2Pair := WithLp.toLp 2 (0, e0)
  have hre := hpos.re_inner_nonneg_right v0
  have hfund : fundamental P_shift = block2Op 1 0 0 (-1) := fundamental_P_shift
  have hWstar : star W_shift = block2Op 0 0 0 leftShift := star_W_shift
  have hconj : W_shift * fundamental P_shift * star W_shift =
      block2Op 0 0 0 (-(unilateralShift * leftShift)) := by
    have hWdef : W_shift = block2Op 0 0 0 unilateralShift := rfl
    have hneg2 : unilateralShift * (-1 : L2Seq →L[ℂ] L2Seq) * leftShift =
        -(unilateralShift * leftShift) := by
      ext1 x; simp
    calc W_shift * fundamental P_shift * star W_shift
        = block2Op 0 0 0 unilateralShift * block2Op 1 0 0 (-1) * block2Op 0 0 0 leftShift := by
            rw [hfund, hWstar, hWdef]
      _ = block2Op 0 0 0 (unilateralShift * (-1)) * block2Op 0 0 0 leftShift := by
            rw [block2Op_mul]
            simp only [mul_zero, zero_mul, add_zero, zero_add]
      _ = block2Op 0 0 0 (unilateralShift * (-1) * leftShift) := by
            rw [block2Op_mul]
            simp only [mul_zero, zero_mul, add_zero, zero_add]
      _ = block2Op 0 0 0 (-(unilateralShift * leftShift)) := by rw [hneg2]
  have hv0_apply : (fundamental P_shift - W_shift * fundamental P_shift * star W_shift) v0 =
      WithLp.toLp 2 (0, -e0) := by
    have hdiff : fundamental P_shift - W_shift * fundamental P_shift * star W_shift =
        block2Op 1 0 0 (-1 + unilateralShift * leftShift) := by
      rw [hconj, hfund, block2Op_sub]
      simp [sub_neg_eq_add]
    rw [hdiff]
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · change (block2Op 1 0 0 (-1 + unilateralShift * leftShift) v0).ofLp.fst n = 0
      rw [block2Op_fst]
      simp [v0]
    · change (block2Op 1 0 0 (-1 + unilateralShift * leftShift) v0).ofLp.snd n = (-e0) n
      rw [block2Op_snd]
      have h0 : unilateralShift (leftShift e0) = 0 := unilateralShift_leftShift_single0
      change (0 : L2Seq) n + (-e0 + unilateralShift (leftShift e0)) n = (-e0) n
      rw [h0, add_zero, lp.coeFn_zero, Pi.zero_apply, zero_add]
  rw [hv0_apply, WithLp.prod_inner_apply] at hre
  have he0norm : ‖e0‖ = 1 := l2Seq_single_norm 0
  have hval : (RCLike.re (⟪(WithLp.ofLp v0).fst, (WithLp.ofLp (WithLp.toLp 2 (0, -e0))).fst⟫_ℂ +
      ⟪(WithLp.ofLp v0).snd, (WithLp.ofLp (WithLp.toLp 2 (0, -e0))).snd⟫_ℂ)) = -1 := by
    have h0 : ⟪(0 : L2Seq), 0⟫_ℂ = 0 := inner_zero_left 0
    have h1 : ⟪e0, -e0⟫_ℂ = -1 := by
      rw [inner_neg_right, inner_self_eq_norm_sq_to_K, he0norm]; norm_num
    change (⟪(0 : L2Seq), 0⟫_ℂ + ⟪e0, -e0⟫_ℂ).re = -1
    rw [h0, h1, zero_add, Complex.neg_re, Complex.one_re]
  rw [hval] at hre
  linarith

theorem W_shift_not_biContractive : ¬ BiContractive P_shift W_shift :=
  fun h => W_shift_not_right_ZContractive h.2

/-- **E7 Witness (Part C):** Even though `W_shift` is left `Z_P`-contractive,
the PG denominator `denominator P_shift W_shift = diag(1, unilateralShift)` is NOT a unit! -/
theorem W_shift_denominator_not_isUnit : ¬ IsUnit (denominator P_shift W_shift) := by
  intro ⟨u, hu⟩
  have hden : denominator P_shift W_shift = block2Op 1 0 0 unilateralShift := by
    unfold denominator complementIdempotent
    rw [← block2Op_one, P_shift, W_shift, block2Op_sub, block2Op_mul, block2Op_add]
    simp
  let e0 : L2Seq := lp.single 2 (0 : ℕ) (1 : ℂ)
  let v0 : L2Pair := WithLp.toLp 2 (0, e0)
  have hmul : (denominator P_shift W_shift * (↑u⁻¹ : L2Pair →L[ℂ] L2Pair)) v0 = v0 := by
    rw [← hu, Units.mul_inv]; rfl
  rw [hden] at hmul
  have hsnd : (WithLp.ofLp ((block2Op 1 0 0 unilateralShift) ((↑u⁻¹ : L2Pair →L[ℂ] L2Pair) v0))).snd 0 =
      (WithLp.ofLp v0).snd 0 :=
    congrArg (fun z : L2Pair => (WithLp.ofLp z).snd 0) hmul
  rw [block2Op_snd] at hsnd
  have hL : ((0 : L2Seq →L[ℂ] L2Seq) (WithLp.ofLp ((↑u⁻¹ : L2Pair →L[ℂ] L2Pair) v0)).fst +
      unilateralShift (WithLp.ofLp ((↑u⁻¹ : L2Pair →L[ℂ] L2Pair) v0)).snd) 0 = 0 := by
    simp only [zero_apply, zero_add]
    rfl
  have hR : (WithLp.ofLp v0).snd 0 = 1 := by
    simp [v0, e0, lp.single_apply]
  rw [hL, hR] at hsnd
  exact zero_ne_one hsnd

/-- **OpenGauss T16 Witness (Hilbert-space operators):** Non-commuting operators on `L2Pair`. -/
theorem l2Pair_noncomm_witness :
    ∃ A B : L2Pair →L[ℂ] L2Pair, A * B ≠ B * A := by
  let S : L2Pair →L[ℂ] L2Pair := block2Op 0 1 1 0
  refine ⟨P_shift, S, fun h => ?_⟩
  let v : L2Pair := WithLp.toLp 2 (0, lp.single 2 (0 : ℕ) (1 : ℂ))
  have hv := congrArg (fun T : L2Pair →L[ℂ] L2Pair => (WithLp.ofLp (T v)).fst 0) h
  have h1 : (WithLp.ofLp ((P_shift * S) v)).fst 0 = 1 := by
    have hPS : P_shift * S = block2Op 0 1 0 0 := by
      simp [P_shift, S, block2Op_mul]
    rw [hPS, block2Op_fst]
    simp [v, lp.single_apply]
  have h2 : (WithLp.ofLp ((S * P_shift) v)).fst 0 = 0 := by
    have hSP : S * P_shift = block2Op 0 0 1 0 := by
      simp [P_shift, S, block2Op_mul]
    rw [hSP, block2Op_fst]
    simp [v]
  rw [h1, h2] at hv
  exact one_ne_zero hv

/-- **OpenGauss T16 Witness (`Matrix (Fin 2) (Fin 2) ℂ`):** Explicit non-commuting matrices. -/
theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h01

end UnilateralShiftWitness

/-! ## Part 3. Sign-Oriented Livšic–Potapov Duality & Harris Rectangular `P A Q` Defect (E7) -/

section LivsicPotapovDuality

section CStarLivsic

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Livšic characteristic operator function `Θ(z) = 1 + 2i C* R_z C J`
for `R_z = (z • 1 - T)⁻¹`. -/
def livsicTheta (C J R_z : A) : A :=
  1 + (2 * Complex.I) • (star C * R_z * C * J)

omit [PartialOrder A] [StarOrderedRing A] in
private lemma resolvent_sub_star_left {T C J R_z : A} {z : ℂ}
    (hT : T - star T = (2 * Complex.I) • (C * J * star C))
    (hRL : R_z * (z • 1 - T) = 1) :
    R_z - star R_z =
      (-(2 * Complex.I * (z.im : ℂ))) • (R_z * star R_z) +
        (2 * Complex.I) • (R_z * (C * J * star C) * star R_z) := by
  have hRL_star : (star z • 1 - star T) * star R_z = 1 := by
    have h := congrArg star hRL
    simpa [star_mul, star_sub, star_smul, star_one] using h
  have hdiff_z : (star z - z : ℂ) = -(2 * Complex.I * (z.im : ℂ)) := by
    apply Complex.ext
    · simp
    · simp; ring
  have hmid : (star z • (1 : A) - star T) - (z • (1 : A) - T) =
      (-(2 * Complex.I * (z.im : ℂ))) • (1 : A) + (2 * Complex.I) • (C * J * star C) := by
    calc (star z • (1 : A) - star T) - (z • (1 : A) - T)
        = (star z - z) • (1 : A) + (T - star T) := by
            rw [sub_smul]; abel
      _ = (-(2 * Complex.I * (z.im : ℂ))) • (1 : A) + (2 * Complex.I) • (C * J * star C) := by
            rw [hdiff_z, hT]
  calc R_z - star R_z
      = R_z * 1 - 1 * star R_z := by rw [mul_one, one_mul]
    _ = R_z * ((star z • 1 - star T) * star R_z) - (R_z * (z • 1 - T)) * star R_z := by
          rw [hRL_star, hRL]
    _ = R_z * ((star z • (1 : A) - star T) - (z • (1 : A) - T)) * star R_z := by
          noncomm_ring
    _ = R_z * ((-(2 * Complex.I * (z.im : ℂ))) • (1 : A) +
          (2 * Complex.I) • (C * J * star C)) * star R_z := by rw [hmid]
    _ = (-(2 * Complex.I * (z.im : ℂ))) • (R_z * star R_z) +
          (2 * Complex.I) • (R_z * (C * J * star C) * star R_z) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]

omit [PartialOrder A] [StarOrderedRing A] in
private lemma resolvent_sub_star_right {T C J R_z : A} {z : ℂ}
    (hT : T - star T = (2 * Complex.I) • (C * J * star C))
    (hRR : (z • 1 - T) * R_z = 1) :
    R_z - star R_z =
      (-(2 * Complex.I * (z.im : ℂ))) • (star R_z * R_z) +
        (2 * Complex.I) • (star R_z * (C * J * star C) * R_z) := by
  have hRR_star : star R_z * (star z • 1 - star T) = 1 := by
    have h := congrArg star hRR
    simpa [star_mul, star_sub, star_smul, star_one] using h
  have hdiff_z : (star z - z : ℂ) = -(2 * Complex.I * (z.im : ℂ)) := by
    apply Complex.ext
    · simp
    · simp; ring
  have hmid : (star z • (1 : A) - star T) - (z • (1 : A) - T) =
      (-(2 * Complex.I * (z.im : ℂ))) • (1 : A) + (2 * Complex.I) • (C * J * star C) := by
    calc (star z • (1 : A) - star T) - (z • (1 : A) - T)
        = (star z - z) • (1 : A) + (T - star T) := by
            rw [sub_smul]; abel
      _ = (-(2 * Complex.I * (z.im : ℂ))) • (1 : A) + (2 * Complex.I) • (C * J * star C) := by
            rw [hdiff_z, hT]
  calc R_z - star R_z
      = 1 * R_z - star R_z * 1 := by rw [one_mul, mul_one]
    _ = (star R_z * (star z • 1 - star T)) * R_z - star R_z * ((z • 1 - T) * R_z) := by
          rw [hRR_star, hRR]
    _ = star R_z * ((star z • (1 : A) - star T) - (z • (1 : A) - T)) * R_z := by
          noncomm_ring
    _ = star R_z * ((-(2 * Complex.I * (z.im : ℂ))) • (1 : A) +
          (2 * Complex.I) • (C * J * star C)) * R_z := by rw [hmid]
    _ = (-(2 * Complex.I * (z.im : ℂ))) • (star R_z * R_z) +
          (2 * Complex.I) • (star R_z * (C * J * star C) * R_z) := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one]

omit [PartialOrder A] [StarOrderedRing A] in
/-- **Sign-Oriented Livšic–Potapov Resolvent Identity (E7):**
`Θ(z) J Θ(z)* - J = 4 (Im z) C* R_z R_z* C`. -/
theorem livsic_resolvent_identity {T C J R_z : A} {z : ℂ}
    (hJ_sq : J * J = 1) (hJ_star : star J = J)
    (hT : T - star T = (2 * Complex.I) • (C * J * star C))
    (hRL : R_z * (z • 1 - T) = 1) :
    livsicTheta C J R_z * J * star (livsicTheta C J R_z) - J =
      ((4 * z.im : ℝ) : ℂ) • (star C * R_z * star R_z * C) := by
  have hstar_theta : star (livsicTheta C J R_z) =
      1 + (-2 * Complex.I) • (J * star C * star R_z * C) := by
    unfold livsicTheta
    rw [star_add, star_one, star_smul]
    have hc : star (2 * Complex.I) = -2 * Complex.I := by
      simp
    rw [hc, star_mul, star_mul, star_mul, hJ_star, star_star, mul_assoc, mul_assoc]
  have h2i_sq : (2 * Complex.I) * (-2 * Complex.I) = (4 : ℂ) := by
    calc (2 * Complex.I) * (-2 * Complex.I) = -4 * (Complex.I * Complex.I) := by ring
      _ = 4 := by rw [Complex.I_mul_I]; ring
  have h2i_sq' : (2 * Complex.I) * (-(2 * Complex.I * (z.im : ℂ))) = ((4 * z.im : ℝ) : ℂ) := by
    calc (2 * Complex.I) * (-(2 * Complex.I * (z.im : ℂ)))
        = -4 * (Complex.I * Complex.I) * (z.im : ℂ) := by ring
      _ = 4 * (z.im : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = ((4 * z.im : ℝ) : ℂ) := by push_cast; ring
  have h2i_sq'' : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by
    calc (2 * Complex.I) * (2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hexpand : livsicTheta C J R_z * J * star (livsicTheta C J R_z) - J =
      (2 * Complex.I) • (star C * (R_z - star R_z) * C) +
        (4 : ℂ) • (star C * (R_z * (C * J * star C) * star R_z) * C) := by
    let P₁ : A := star C * R_z * C * J
    let P₂ : A := J * star C * star R_z * C
    have hL : livsicTheta C J R_z = 1 + (2 * Complex.I) • P₁ := rfl
    have hR : star (livsicTheta C J R_z) = 1 + (-2 * Complex.I) • P₂ := hstar_theta
    have hJ1 : P₁ * J = star C * R_z * C := by
      dsimp [P₁]; rw [mul_assoc (star C * R_z * C) J J, hJ_sq, mul_one]
    have hJ2 : J * P₂ = star C * star R_z * C := by
      dsimp [P₂]
      calc J * (J * star C * star R_z * C) = (J * J) * star C * star R_z * C := by noncomm_ring
        _ = star C * star R_z * C := by rw [hJ_sq, one_mul]
    have hJ3 : P₁ * (J * P₂) = star C * (R_z * (C * J * star C) * star R_z) * C := by
      rw [hJ2]; dsimp [P₁]; noncomm_ring
    calc livsicTheta C J R_z * J * star (livsicTheta C J R_z) - J
        = (1 + (2 * Complex.I) • P₁) * J * (1 + (-2 * Complex.I) • P₂) - J := by rw [← hL, hR]
      _ = J + (2 * Complex.I) • (P₁ * J) + (-2 * Complex.I) • (J * P₂) +
            ((2 * Complex.I) * (-2 * Complex.I)) • (P₁ * (J * P₂)) - J := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_add, smul_smul, mul_assoc]
            module
      _ = (2 * Complex.I) • (star C * R_z * C) + (-2 * Complex.I) • (star C * star R_z * C) +
            (4 : ℂ) • (star C * (R_z * (C * J * star C) * star R_z) * C) := by
            rw [hJ3, hJ1, hJ2, h2i_sq]; module
      _ = (2 * Complex.I) • (star C * (R_z - star R_z) * C) +
            (4 : ℂ) • (star C * (R_z * (C * J * star C) * star R_z) * C) := by
            congr 1
            rw [mul_sub, sub_mul, smul_sub, sub_eq_add_neg, ← neg_smul]
            congr 2
            ring
  rw [hexpand, resolvent_sub_star_left hT hRL]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
    h2i_sq', h2i_sq'']
  rw [add_assoc, ← add_smul, show (-4 : ℂ) + 4 = 0 by norm_num, zero_smul, add_zero]
  simp only [mul_assoc]

omit [PartialOrder A] [StarOrderedRing A] in
/-- **Dual Sign-Oriented Livšic–Potapov Resolvent Identity (E7):**
`Θ(z)* J Θ(z) - J = 4 (Im z) J C* R_z* R_z C J`. -/
theorem livsic_dual_resolvent_identity {T C J R_z : A} {z : ℂ}
    (hJ_star : star J = J)
    (hT : T - star T = (2 * Complex.I) • (C * J * star C))
    (hRR : (z • 1 - T) * R_z = 1) :
    star (livsicTheta C J R_z) * J * livsicTheta C J R_z - J =
      ((4 * z.im : ℝ) : ℂ) • (J * star C * star R_z * R_z * C * J) := by
  have hstar_theta : star (livsicTheta C J R_z) =
      1 + (-2 * Complex.I) • (J * star C * star R_z * C) := by
    unfold livsicTheta
    rw [star_add, star_one, star_smul]
    have hc : star (2 * Complex.I) = -2 * Complex.I := by
      simp
    rw [hc, star_mul, star_mul, star_mul, hJ_star, star_star, mul_assoc, mul_assoc]
  have h2i_sq : (-2 * Complex.I) * (2 * Complex.I) = (4 : ℂ) := by
    calc (-2 * Complex.I) * (2 * Complex.I) = -4 * (Complex.I * Complex.I) := by ring
      _ = 4 := by rw [Complex.I_mul_I]; ring
  have h2i_sq' : (2 * Complex.I) * (-(2 * Complex.I * (z.im : ℂ))) = ((4 * z.im : ℝ) : ℂ) := by
    calc (2 * Complex.I) * (-(2 * Complex.I * (z.im : ℂ)))
        = -4 * (Complex.I * Complex.I) * (z.im : ℂ) := by ring
      _ = 4 * (z.im : ℂ) := by rw [Complex.I_mul_I]; ring
      _ = ((4 * z.im : ℝ) : ℂ) := by push_cast; ring
  have h2i_sq'' : (2 * Complex.I) * (2 * Complex.I) = (-4 : ℂ) := by
    calc (2 * Complex.I) * (2 * Complex.I) = 4 * (Complex.I * Complex.I) := by ring
      _ = -4 := by rw [Complex.I_mul_I]; ring
  have hexpand : star (livsicTheta C J R_z) * J * livsicTheta C J R_z - J =
      (2 * Complex.I) • (J * star C * (R_z - star R_z) * C * J) +
        (4 : ℂ) • (J * star C * (star R_z * (C * J * star C) * R_z) * C * J) := by
    let P₁ : A := star C * R_z * C * J
    let P₂ : A := J * star C * star R_z * C
    have hL : livsicTheta C J R_z = 1 + (2 * Complex.I) • P₁ := rfl
    have hR : star (livsicTheta C J R_z) = 1 + (-2 * Complex.I) • P₂ := hstar_theta
    have hJ2 : J * P₁ = J * star C * R_z * C * J := by dsimp [P₁]; noncomm_ring
    have hJ2' : P₂ * J = J * star C * star R_z * C * J := rfl
    have hJ3 : P₂ * J * P₁ = J * star C * (star R_z * (C * J * star C) * R_z) * C * J := by
      dsimp [P₁, P₂]; noncomm_ring
    calc star (livsicTheta C J R_z) * J * livsicTheta C J R_z - J
        = (1 + (-2 * Complex.I) • P₂) * J * (1 + (2 * Complex.I) • P₁) - J := by rw [← hL, hR]
      _ = J + (-2 * Complex.I) • (P₂ * J) + (2 * Complex.I) • (J * P₁) +
            ((-2 * Complex.I) * (2 * Complex.I)) • (P₂ * J * P₁) - J := by
            simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
              smul_add, smul_smul, mul_assoc]
            module
      _ = (-2 * Complex.I) • (J * star C * star R_z * C * J) +
            (2 * Complex.I) • (J * star C * R_z * C * J) +
            (4 : ℂ) • (J * star C * (star R_z * (C * J * star C) * R_z) * C * J) := by
            rw [hJ3, hJ2, hJ2', h2i_sq]; module
      _ = (2 * Complex.I) • (J * star C * (R_z - star R_z) * C * J) +
            (4 : ℂ) • (J * star C * (star R_z * (C * J * star C) * R_z) * C * J) := by
            congr 1
            rw [mul_sub, sub_mul, sub_mul, smul_sub, sub_eq_add_neg, add_comm, ← neg_smul]
            simp only [mul_assoc]
            congr 3
            ring
  rw [hexpand, resolvent_sub_star_right hT hRR]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_smul,
    h2i_sq', h2i_sq'']
  rw [add_assoc, ← add_smul, show (-4 : ℂ) + 4 = 0 by norm_num, zero_smul, add_zero]
  simp only [mul_assoc]

private lemma real_nonneg_smul_mul_star_nonneg {r : ℝ} (hr : 0 ≤ r) (X : A) :
    (0 : A) ≤ (r : ℂ) • (X * star X) := by
  have hsq : ((Real.sqrt r : ℂ) • X) * star ((Real.sqrt r : ℂ) • X) = (r : ℂ) • (X * star X) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hr
  rw [← hsq]
  exact mul_star_self_nonneg _

private lemma real_nonneg_smul_star_mul_nonneg {r : ℝ} (hr : 0 ≤ r) (X : A) :
    (0 : A) ≤ (r : ℂ) • (star X * X) := by
  have hsq : star ((Real.sqrt r : ℂ) • X) * ((Real.sqrt r : ℂ) • X) = (r : ℂ) • (star X * X) := by
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt hr
  rw [← hsq]
  exact star_mul_self_nonneg _

/-- On `Im z ≥ 0`, Livšic's `Θ(z)` is `BiExpansive p` for `J = fundamental p`. -/
theorem livsic_biExpansive_upperHalf {p T C R_z : A} {z : ℂ}
    (hp : IsStarProjection p)
    (hT : T - star T = (2 * Complex.I) • (C * fundamental p * star C))
    (hRL : R_z * (z • 1 - T) = 1) (hRR : (z • 1 - T) * R_z = 1)
    (hz : 0 ≤ z.im) :
    BiExpansive p (livsicTheta C (fundamental p) R_z) := by
  have hJ_sq : fundamental p * fundamental p = 1 :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.pointReflection_idempotent_involution
      hp.isIdempotentElem
  have hJ_star : star (fundamental p) = fundamental p := by
    unfold fundamental InfoGeometry.OperatorAlgebra.PeirceSpine.invS
    rw [star_sub, star_sub, star_one, hp.isSelfAdjoint]
  constructor
  · apply sub_nonneg.mp
    rw [livsic_dual_resolvent_identity hJ_star hT hRR]
    have h4 : 0 ≤ 4 * z.im := by linarith [hz]
    have hrew : ((4 * z.im : ℝ) : ℂ) • (fundamental p * star C * star R_z * R_z * C * fundamental p) =
        ((4 * z.im : ℝ) : ℂ) • (star (R_z * C * fundamental p) * (R_z * C * fundamental p)) := by
      congr 1
      rw [star_mul, star_mul, hJ_star]
      noncomm_ring
    rw [hrew]
    exact real_nonneg_smul_star_mul_nonneg h4 _
  · apply sub_nonneg.mp
    rw [livsic_resolvent_identity hJ_sq hJ_star hT hRL]
    have h4 : 0 ≤ 4 * z.im := by linarith [hz]
    have hrew : ((4 * z.im : ℝ) : ℂ) • (star C * R_z * star R_z * C) =
        ((4 * z.im : ℝ) : ℂ) • ((star C * R_z) * star (star C * R_z)) := by
      congr 1
      rw [star_mul, star_star]
      noncomm_ring
    rw [hrew]
    exact real_nonneg_smul_mul_star_nonneg h4 _

/-- On `Im z ≤ 0`, Livšic's `Θ(z)` is `BiContractive p` for `J = fundamental p`. -/
theorem livsic_biContractive_lowerHalf {p T C R_z : A} {z : ℂ}
    (hp : IsStarProjection p)
    (hT : T - star T = (2 * Complex.I) • (C * fundamental p * star C))
    (hRL : R_z * (z • 1 - T) = 1) (hRR : (z • 1 - T) * R_z = 1)
    (hz : z.im ≤ 0) :
    BiContractive p (livsicTheta C (fundamental p) R_z) := by
  have hJ_sq : fundamental p * fundamental p = 1 :=
    InfoGeometry.Core.IdempotentGraphGrassmannian.pointReflection_idempotent_involution
      hp.isIdempotentElem
  have hJ_star : star (fundamental p) = fundamental p := by
    unfold fundamental InfoGeometry.OperatorAlgebra.PeirceSpine.invS
    rw [star_sub, star_sub, star_one, hp.isSelfAdjoint]
  constructor
  · apply sub_nonneg.mp
    have hneg : fundamental p - star (livsicTheta C (fundamental p) R_z) * fundamental p *
        livsicTheta C (fundamental p) R_z =
        -(star (livsicTheta C (fundamental p) R_z) * fundamental p *
          livsicTheta C (fundamental p) R_z - fundamental p) := by abel
    rw [hneg, livsic_dual_resolvent_identity hJ_star hT hRR, ← neg_smul]
    have h4 : 0 ≤ -(4 * z.im) := by linarith [hz]
    have hrew : (-((4 * z.im : ℝ) : ℂ)) •
          (fundamental p * star C * star R_z * R_z * C * fundamental p) =
        ((-(4 * z.im) : ℝ) : ℂ) •
          (star (R_z * C * fundamental p) * (R_z * C * fundamental p)) := by
      have h1 : fundamental p * star C * star R_z * R_z * C * fundamental p =
          star (R_z * C * fundamental p) * (R_z * C * fundamental p) := by
        rw [star_mul, star_mul, hJ_star]; noncomm_ring
      have h2 : (-((4 * z.im : ℝ) : ℂ)) = ((-(4 * z.im) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2]
    rw [hrew]
    exact real_nonneg_smul_star_mul_nonneg h4 _
  · apply sub_nonneg.mp
    have hneg : fundamental p - livsicTheta C (fundamental p) R_z * fundamental p *
        star (livsicTheta C (fundamental p) R_z) =
        -(livsicTheta C (fundamental p) R_z * fundamental p *
          star (livsicTheta C (fundamental p) R_z) - fundamental p) := by abel
    rw [hneg, livsic_resolvent_identity hJ_sq hJ_star hT hRL, ← neg_smul]
    have h4 : 0 ≤ -(4 * z.im) := by linarith [hz]
    have hrew : (-((4 * z.im : ℝ) : ℂ)) • (star C * R_z * star R_z * C) =
        ((-(4 * z.im) : ℝ) : ℂ) • ((star C * R_z) * star (star C * R_z)) := by
      have h1 : star C * R_z * star R_z * C = (star C * R_z) * star (star C * R_z) := by
        rw [star_mul, star_star]; noncomm_ring
      have h2 : (-((4 * z.im : ℝ) : ℂ)) = ((-(4 * z.im) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2]
    rw [hrew]
    exact real_nonneg_smul_mul_star_nonneg h4 _

/-- Pointwise complementary PG contraction on `Im z ≥ 0` via `PotapovGinzburgAnalytic`. -/
theorem livsic_complementPG_contractive_upperHalf {p T C R_z : A} {z : ℂ}
    (hp : IsStarProjection p)
    (hT : T - star T = (2 * Complex.I) • (C * fundamental p * star C))
    (hRL : R_z * (z • 1 - T) = 1) (hRR : (z • 1 - T) * R_z = 1)
    (hz : 0 ≤ z.im) :
    ‖complementFamily p (fun _ => livsicTheta C (fundamental p) R_z) z‖ ≤ 1 :=
  norm_complementFamily_le_one p _ z hp (livsic_biExpansive_upperHalf hp hT hRL hRR hz)

/-- **Analytic & Contractive Complementary Livšic PG Family on `Im z ≥ 0` (E7):**
For `Θ(z) = livsicTheta C (fundamental p) (Ring.inverse (z • 1 - T))`, `PG_Q(Θ(z))`
is both `AnalyticOnNhd` and `‖·‖ ≤ 1` on any resolvent domain `U ⊆ {z | 0 ≤ z.im}`. -/
theorem livsic_complementPG_analytic_upperHalf (p T C : A) (U : Set ℂ)
    (hp : IsStarProjection p)
    (hT : T - star T = (2 * Complex.I) • (C * fundamental p * star C))
    (hU_im : ∀ z ∈ U, 0 ≤ z.im)
    (hU_res : ∀ z ∈ U, IsUnit (z • (1 : A) - T)) :
    let Θ : ℂ → A := fun z => livsicTheta C (fundamental p) (Ring.inverse (z • (1 : A) - T))
    AnalyticOnNhd ℂ (complementFamily p Θ) U ∧
      ∀ z ∈ U, ‖complementFamily p Θ z‖ ≤ 1 := by
  intro Θ
  have hres_an : AnalyticOnNhd ℂ (fun z : ℂ => Ring.inverse (z • (1 : A) - T)) U := by
    have hlin : AnalyticOnNhd ℂ (fun z : ℂ => z • (1 : A) - T) U :=
      (analyticOnNhd_id.smul analyticOnNhd_const).sub analyticOnNhd_const
    exact (analyticOnNhd_inverse (𝕜 := ℂ) (A := A)).comp hlin hU_res
  have hΘ_an : AnalyticOnNhd ℂ Θ U := by
    dsimp [Θ, livsicTheta]
    exact analyticOnNhd_const.add
      (analyticOnNhd_const.smul (((analyticOnNhd_const.mul hres_an).mul analyticOnNhd_const).mul
        analyticOnNhd_const))
  have hbi : ∀ z ∈ U, BiExpansive p (Θ z) := by
    intro z hz
    have hRL : Ring.inverse (z • (1 : A) - T) * (z • (1 : A) - T) = 1 :=
      Ring.inverse_mul_cancel _ (hU_res z hz)
    have hRR : (z • (1 : A) - T) * Ring.inverse (z • (1 : A) - T) = 1 :=
      Ring.mul_inverse_cancel _ (hU_res z hz)
    exact livsic_biExpansive_upperHalf hp hT hRL hRR (hU_im z hz)
  exact analytic_contraction_of_biExpansive p Θ U hp hΘ_an hbi

end CStarLivsic

section LivsicUpperHalfExpansionWitness

/-- Concrete 2-dimensional complex Hilbert space `ℂ ⊕₂ ℂ` for the Livšic expansion witness. -/
abbrev H2C : Type := WithLp 2 (ℂ × ℂ)

private noncomputable def proj1H2C : H2C →L[ℂ] H2C :=
  let e : H2C ≃L[ℂ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ
  (e.symm.toContinuousLinearMap).comp
    (((ContinuousLinearMap.fst ℂ ℂ ℂ).prod 0).comp e.toContinuousLinearMap)

private lemma proj1H2C_apply (x y : ℂ) :
    proj1H2C (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (x, (0 : ℂ)) := rfl

private lemma h2c_ext {u v : H2C}
    (hf : (WithLp.ofLp u).fst = (WithLp.ofLp v).fst)
    (hs : (WithLp.ofLp u).snd = (WithLp.ofLp v).snd) : u = v :=
  (WithLp.ofLp_injective 2) (Prod.ext hf hs)

private lemma proj1H2C_isStarProjection : IsStarProjection proj1H2C := by
  refine ⟨?_, ?_⟩
  · ext1 v
    refine h2c_ext ?_ ?_ <;> simp [proj1H2C]
  · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp [proj1H2C]

/-- **E7 Intrusion 3 Witness:** On `Im z > 0` (`z = 2i`), `PG_P(Θ(z))` has norm `≥ 3 > 1`
(strict expansion!), whereas `PG_Q(Θ(z))` has norm `≤ 1` (passive contraction). -/
theorem livsic_upperHalf_PG_P_expansion_witness :
    ∃ (p T C R_z : H2C →L[ℂ] H2C) (z : ℂ) (_ : IsStarProjection p)
      (hD : IsUnit (denominator p (livsicTheta C (fundamental p) R_z))),
      0 < z.im ∧
      T - star T = (2 * Complex.I) • (C * fundamental p * star C) ∧
      R_z * (z • 1 - T) = 1 ∧ (z • 1 - T) * R_z = 1 ∧
      1 < ‖transform p (livsicTheta C (fundamental p) R_z) hD‖ ∧
      ‖complementFamily p (fun _ => livsicTheta C (fundamental p) R_z) z‖ ≤ 1 := by
  let p := proj1H2C
  let hp : IsStarProjection p := proj1H2C_isStarProjection
  let T : H2C →L[ℂ] H2C := Complex.I • p
  let C : H2C →L[ℂ] H2C := p
  let z : ℂ := (2 : ℂ) * Complex.I
  let e : H2C ≃L[ℂ] ℂ × ℂ := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ
  let R_z : H2C →L[ℂ] H2C :=
    (e.symm.toContinuousLinearMap).comp
      ((((-Complex.I) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
        ((-(2 : ℂ)⁻¹ * Complex.I) • ContinuousLinearMap.snd ℂ ℂ ℂ)).comp
       e.toContinuousLinearMap)
  have hT_eq : T - star T = (2 * Complex.I) • (C * fundamental p * star C) := by
    have hps : star p = p := hp.isSelfAdjoint
    have hpp : p * p = p := hp.isIdempotentElem
    have hpf : C * fundamental p * star C = p := by
      unfold fundamental InfoGeometry.OperatorAlgebra.PeirceSpine.invS
      dsimp [C]
      rw [hps]
      have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
      rw [mul_sub, h1, sub_zero, hpp, hpp]
    rw [hpf]
    have hstarT : star T = (-Complex.I) • p := by
      dsimp [T]
      rw [star_smul, hps, Complex.star_def, Complex.conj_I]
    rw [hstarT]
    ext1 v
    refine h2c_ext ?_ ?_ <;> (simp [T]; ring)
  have hRL : R_z * (z • 1 - T) = 1 := by
    ext1 v
    refine h2c_ext ?_ ?_
    · change -Complex.I * (z * (WithLp.ofLp v).fst - Complex.I * (WithLp.ofLp v).fst) =
        (WithLp.ofLp v).fst
      dsimp [z]
      calc -Complex.I * (2 * Complex.I * (WithLp.ofLp v).fst - Complex.I * (WithLp.ofLp v).fst)
          = -(Complex.I * Complex.I) * (WithLp.ofLp v).fst := by ring
        _ = (WithLp.ofLp v).fst := by rw [Complex.I_mul_I]; ring
    · change (-(2 : ℂ)⁻¹ * Complex.I) * (z * (WithLp.ofLp v).snd - Complex.I * 0) =
        (WithLp.ofLp v).snd
      dsimp [z]
      calc (-(2 : ℂ)⁻¹ * Complex.I) * (2 * Complex.I * (WithLp.ofLp v).snd - Complex.I * 0)
          = -(Complex.I * Complex.I) * (WithLp.ofLp v).snd := by ring
        _ = (WithLp.ofLp v).snd := by rw [Complex.I_mul_I]; ring
  have hRR : (z • 1 - T) * R_z = 1 := by
    ext1 v
    refine h2c_ext ?_ ?_
    · change z * (-Complex.I * (WithLp.ofLp v).fst) -
          Complex.I * (-Complex.I * (WithLp.ofLp v).fst) = (WithLp.ofLp v).fst
      dsimp [z]
      calc 2 * Complex.I * (-Complex.I * (WithLp.ofLp v).fst) -
            Complex.I * (-Complex.I * (WithLp.ofLp v).fst)
          = -(Complex.I * Complex.I) * (WithLp.ofLp v).fst := by ring
        _ = (WithLp.ofLp v).fst := by rw [Complex.I_mul_I]; ring
    · change z * ((-(2 : ℂ)⁻¹ * Complex.I) * (WithLp.ofLp v).snd) - Complex.I * 0 =
        (WithLp.ofLp v).snd
      dsimp [z]
      calc 2 * Complex.I * ((-(2 : ℂ)⁻¹ * Complex.I) * (WithLp.ofLp v).snd) - Complex.I * 0
          = -(Complex.I * Complex.I) * (WithLp.ofLp v).snd := by ring
        _ = (WithLp.ofLp v).snd := by rw [Complex.I_mul_I]; ring
  have hΘ_apply : ∀ a b : ℂ,
      livsicTheta C (fundamental p) R_z (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (3 * a, b) := by
    intro a b
    unfold livsicTheta
    have hps : star p = p := hp.isSelfAdjoint
    have hp_ab : p (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (a, 0) := proj1H2C_apply a b
    have hf : fundamental p (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (a, -b) := by
      unfold fundamental InfoGeometry.OperatorAlgebra.PeirceSpine.invS
      refine h2c_ext ?_ ?_
      · change (p (WithLp.toLp 2 (a, b))).ofLp.fst -
            (WithLp.toLp 2 (a, b) - p (WithLp.toLp 2 (a, b))).ofLp.fst = a
        rw [hp_ab]; simp
      · change (p (WithLp.toLp 2 (a, b))).ofLp.snd -
            (WithLp.toLp 2 (a, b) - p (WithLp.toLp 2 (a, b))).ofLp.snd = -b
        rw [hp_ab]; simp
    have hR : R_z (WithLp.toLp 2 (a, 0)) = WithLp.toLp 2 (-Complex.I * a, 0) :=
      h2c_ext (by simp [R_z, e]) (by simp [R_z, e])
    have h1 : (star C * R_z * C * fundamental p) (WithLp.toLp 2 (a, b)) =
        WithLp.toLp 2 (-Complex.I * a, 0) := by
      change (star C) (R_z (C (fundamental p (WithLp.toLp 2 (a, b))))) = _
      dsimp [C, p]
      rw [hps, hf, proj1H2C_apply a (-b), hR, proj1H2C_apply]
    refine h2c_ext ?_ ?_
    · change a + (2 * Complex.I) * ((star C * R_z * C * fundamental p) (WithLp.toLp 2 (a, b))).ofLp.fst =
        3 * a
      rw [h1]
      calc a + 2 * Complex.I * (-Complex.I * a)
          = a - 2 * (Complex.I * Complex.I) * a := by ring
        _ = 3 * a := by rw [Complex.I_mul_I]; ring
    · change b + (2 * Complex.I) * ((star C * R_z * C * fundamental p) (WithLp.toLp 2 (a, b))).ofLp.snd = b
      rw [h1]; simp
  have hden1 : denominator p (livsicTheta C (fundamental p) R_z) = 1 := by
    unfold denominator complementIdempotent
    ext1 v
    have hvv : v = WithLp.toLp 2 ((WithLp.ofLp v).fst, (WithLp.ofLp v).snd) := rfl
    have hΘv : livsicTheta C (fundamental p) R_z v =
        WithLp.toLp 2 (3 * (WithLp.ofLp v).fst, (WithLp.ofLp v).snd) := by
      conv_lhs => rw [hvv, hΘ_apply]
    have hpΘv : p (livsicTheta C (fundamental p) R_z v) =
        WithLp.toLp 2 (3 * (WithLp.ofLp v).fst, 0) := by
      rw [hΘv]; exact proj1H2C_apply _ _
    have hpv : p v = WithLp.toLp 2 ((WithLp.ofLp v).fst, 0) :=
      calc p v = p (WithLp.toLp 2 ((WithLp.ofLp v).fst, (WithLp.ofLp v).snd)) := rfl
        _ = WithLp.toLp 2 ((WithLp.ofLp v).fst, 0) := proj1H2C_apply _ _
    refine h2c_ext ?_ ?_
    · change ((livsicTheta C (fundamental p) R_z v).ofLp.fst -
          (p (livsicTheta C (fundamental p) R_z v)).ofLp.fst) + (p v).ofLp.fst =
        (WithLp.ofLp v).fst
      rw [hpΘv, hpv, hΘv]
      simp
    · change ((livsicTheta C (fundamental p) R_z v).ofLp.snd -
          (p (livsicTheta C (fundamental p) R_z v)).ofLp.snd) + (p v).ofLp.snd =
        (WithLp.ofLp v).snd
      rw [hpΘv, hpv, hΘv]
      simp
  have hD : IsUnit (denominator p (livsicTheta C (fundamental p) R_z)) := by
    rw [hden1]; exact isUnit_one
  have htrans : transform p (livsicTheta C (fundamental p) R_z) hD =
      livsicTheta C (fundamental p) R_z := by
    apply (transform_eq_iff _ _ _ _).mpr
    rw [hden1, mul_one]
    unfold numerator complementIdempotent
    ext1 v
    have hvv : v = WithLp.toLp 2 ((WithLp.ofLp v).fst, (WithLp.ofLp v).snd) := rfl
    have hΘv : livsicTheta C (fundamental p) R_z v =
        WithLp.toLp 2 (3 * (WithLp.ofLp v).fst, (WithLp.ofLp v).snd) := by
      conv_lhs => rw [hvv, hΘ_apply]
    have hpΘv : p (livsicTheta C (fundamental p) R_z v) =
        WithLp.toLp 2 (3 * (WithLp.ofLp v).fst, 0) := by
      rw [hΘv]; exact proj1H2C_apply _ _
    have hpv : p v = WithLp.toLp 2 ((WithLp.ofLp v).fst, 0) :=
      calc p v = p (WithLp.toLp 2 ((WithLp.ofLp v).fst, (WithLp.ofLp v).snd)) := rfl
        _ = WithLp.toLp 2 ((WithLp.ofLp v).fst, 0) := proj1H2C_apply _ _
    refine h2c_ext ?_ ?_
    · change (p (livsicTheta C (fundamental p) R_z v)).ofLp.fst +
          ((WithLp.ofLp v).fst - (p v).ofLp.fst) =
        (livsicTheta C (fundamental p) R_z v).ofLp.fst
      rw [hpΘv, hpv, hΘv]
      simp
    · change (p (livsicTheta C (fundamental p) R_z v)).ofLp.snd +
          ((WithLp.ofLp v).snd - (p v).ofLp.snd) =
        (livsicTheta C (fundamental p) R_z v).ofLp.snd
      rw [hpΘv, hpv, hΘv]
      simp
  have hnorm_gt : 1 < ‖transform p (livsicTheta C (fundamental p) R_z) hD‖ := by
    rw [htrans]
    let v1 : H2C := WithLp.toLp 2 (1, 0)
    have hv1_norm : ‖v1‖ = 1 := by
      have hsq : ‖v1‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [v1]
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hΘv1_norm : ‖livsicTheta C (fundamental p) R_z v1‖ = 3 := by
      have heq := hΘ_apply 1 0
      change livsicTheta C (fundamental p) R_z v1 = WithLp.toLp 2 (3 * 1, 0) at heq
      rw [heq]
      have hsq : ‖WithLp.toLp 2 ((3 : ℂ) * 1, (0 : ℂ))‖ ^ 2 = 3 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    have hle := (livsicTheta C (fundamental p) R_z).le_opNorm v1
    rw [hv1_norm, mul_one, hΘv1_norm] at hle
    linarith
  have hzim : 0 < z.im := by simp [z]
  exact ⟨p, T, C, R_z, z, hp, hD, hzim, hT_eq, hRL, hRR, hnorm_gt,
    livsic_complementPG_contractive_upperHalf hp hT_eq hRL hRR hzim.le⟩

end LivsicUpperHalfExpansionWitness

section HarrisRectangularDefect

variable {R : Type*} [Ring R] [StarRing R]

/-- Harris rectangular left defect `P - S S*` on `P R Q`. -/
def harrisLeftDefect (P S : R) : R := P - S * star S

/-- Harris rectangular right defect `Q - S* S` on `P R Q`. -/
def harrisRightDefect (Q S : R) : R := Q - star S * S

/-- Rectangular defect intertwining `S (Q - S* S) = (P - S S*) S` (no square impedance needed). -/
theorem harris_defect_intertwine {P Q S : R} (hPS : P * S = S) (hSQ : S * Q = S) :
    S * harrisRightDefect Q S = harrisLeftDefect P S * S := by
  unfold harrisRightDefect harrisLeftDefect
  calc S * (Q - star S * S) = S * Q - S * star S * S := by noncomm_ring
    _ = P * S - S * star S * S := by rw [hSQ, hPS]
    _ = (P - S * star S) * S := by noncomm_ring

/-- **Harris Rectangular `P R Q` Möbius Defect Identity (E7):**
For any rectangular corner `A, S ∈ P R Q` (possibly unequal-rank star projections `P, Q`)
with certified corner defect inverses `ΔL_inv ∈ P R P` and `ΔR_inv ∈ Q R Q`,
`(Q - A* S)* ΔR_inv (Q - A* S) - (S - A)* ΔL_inv (S - A) = Q - S* S`. -/
theorem harris_mobius_defect_identity {P Q A S ΔL_inv ΔR_inv : R}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hPA : P * A = A) (hAQ : A * Q = A)
    (hPS : P * S = S)
    (hΔL_left : ΔL_inv * (P - A * star A) = P)
    (hΔL_right : (P - A * star A) * ΔL_inv = P)
    (hΔLP : ΔL_inv * P = ΔL_inv)
    (hΔR_left : ΔR_inv * (Q - star A * A) = Q)
    (hΔR_right : (Q - star A * A) * ΔR_inv = Q)
    (hQΔR : Q * ΔR_inv = ΔR_inv) (hΔRQ : ΔR_inv * Q = ΔR_inv) :
    star (Q - star A * S) * ΔR_inv * (Q - star A * S) -
      star (S - A) * ΔL_inv * (S - A) = harrisRightDefect Q S := by
  have hPA_star : star A * P = star A := by
    have h := congrArg star hPA
    rwa [star_mul, hP.isSelfAdjoint] at h
  have hAQ_star : Q * star A = star A := by
    have h := congrArg star hAQ
    rwa [star_mul, hQ.isSelfAdjoint] at h
  have hinter : A * ΔR_inv = ΔL_inv * A := by
    have h1 : (P - A * star A) * A = A * (Q - star A * A) := by
      calc (P - A * star A) * A = P * A - A * star A * A := by noncomm_ring
        _ = A * Q - A * star A * A := by rw [hPA, hAQ]
        _ = A * (Q - star A * A) := by noncomm_ring
    calc A * ΔR_inv = P * A * ΔR_inv := by rw [hPA]
      _ = (ΔL_inv * (P - A * star A)) * A * ΔR_inv := by rw [hΔL_left]
      _ = ΔL_inv * ((P - A * star A) * A) * ΔR_inv := by noncomm_ring
      _ = ΔL_inv * (A * (Q - star A * A)) * ΔR_inv := by rw [h1]
      _ = ΔL_inv * A * ((Q - star A * A) * ΔR_inv) := by noncomm_ring
      _ = ΔL_inv * A * Q := by rw [hΔR_right]
      _ = ΔL_inv * A := by rw [mul_assoc, hAQ]
  have hinter_star : ΔR_inv * star A = star A * ΔL_inv := by
    have h2 : star A * (P - A * star A) = (Q - star A * A) * star A := by
      calc star A * (P - A * star A) = star A * P - star A * A * star A := by noncomm_ring
        _ = Q * star A - star A * A * star A := by rw [hPA_star, hAQ_star]
        _ = (Q - star A * A) * star A := by noncomm_ring
    calc ΔR_inv * star A = ΔR_inv * (star A * P) := by rw [hPA_star]
      _ = ΔR_inv * star A * P := by rw [mul_assoc]
      _ = ΔR_inv * star A * ((P - A * star A) * ΔL_inv) := by rw [hΔL_right]
      _ = ΔR_inv * (star A * (P - A * star A)) * ΔL_inv := by noncomm_ring
      _ = ΔR_inv * ((Q - star A * A) * star A) * ΔL_inv := by rw [h2]
      _ = (ΔR_inv * (Q - star A * A)) * star A * ΔL_inv := by noncomm_ring
      _ = Q * star A * ΔL_inv := by rw [hΔR_left]
      _ = star A * ΔL_inv := by rw [hAQ_star]
  have hQ_sub : star (Q - star A * S) = Q - star S * A := by
    rw [star_sub, star_mul, star_star, hQ.isSelfAdjoint]
  have hS_sub : star (S - A) = star S - star A := star_sub S A
  have hconst : ΔR_inv - star A * ΔL_inv * A = Q := by
    calc ΔR_inv - star A * ΔL_inv * A
        = ΔR_inv - ΔR_inv * star A * A := by rw [hinter_star]
      _ = ΔR_inv * Q - ΔR_inv * (star A * A) := by rw [hΔRQ, mul_assoc]
      _ = ΔR_inv * (Q - star A * A) := by noncomm_ring
      _ = Q := hΔR_left
  have hquad : star S * A * ΔR_inv * star A * S - star S * ΔL_inv * S = -(star S * S) := by
    calc star S * A * ΔR_inv * star A * S - star S * ΔL_inv * S
        = star S * (ΔL_inv * A) * star A * S - star S * (ΔL_inv * P) * S := by
            rw [mul_assoc (star S) A ΔR_inv, hinter, hΔLP]
      _ = -(star S * (ΔL_inv * (P - A * star A)) * S) := by noncomm_ring
      _ = -(star S * P * S) := by rw [hΔL_left]
      _ = -(star S * S) := by rw [mul_assoc (star S) P S, hPS]
  rw [hQ_sub, hS_sub]
  unfold harrisRightDefect
  calc (Q - star S * A) * ΔR_inv * (Q - star A * S) - (star S - star A) * ΔL_inv * (S - A)
      = (Q * ΔR_inv * Q - (Q * ΔR_inv) * star A * S - star S * (A * ΔR_inv * Q) +
          star S * A * ΔR_inv * star A * S) -
        (star S * ΔL_inv * S - star S * (ΔL_inv * A) - (star A * ΔL_inv) * S +
          star A * ΔL_inv * A) := by noncomm_ring
    _ = (ΔR_inv - ΔR_inv * star A * S - star S * (A * ΔR_inv) +
          star S * A * ΔR_inv * star A * S) -
        (star S * ΔL_inv * S - star S * (A * ΔR_inv) - (ΔR_inv * star A) * S +
          star A * ΔL_inv * A) := by
          rw [hQΔR, hΔRQ, mul_assoc A ΔR_inv Q, hΔRQ, hinter, hinter_star]
    _ = (ΔR_inv - star A * ΔL_inv * A) +
          (star S * A * ΔR_inv * star A * S - star S * ΔL_inv * S) := by noncomm_ring
    _ = Q - star S * S := by rw [hconst, hquad]; noncomm_ring

end HarrisRectangularDefect

section HarrisUnequalRankWitness

private noncomputable def harrisP3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 0, 0; 0, 0, 0]

private noncomputable def harrisQ3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, 0]

private noncomputable def harrisA3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (1 / 2 : ℂ), 0; 0, 0, 0; 0, 0, 0]

private noncomputable def harrisS3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 / 3 : ℂ), (1 / 4 : ℂ), 0; 0, 0, 0; 0, 0, 0]

private noncomputable def harrisDLInv3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(4 / 3 : ℂ), 0, 0; 0, 0, 0; 0, 0, 0]

private noncomputable def harrisDRInv3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, 0, 0; 0, (4 / 3 : ℂ), 0; 0, 0, 0]

/-- Concrete unequal-rank `3 × 3` matrix witness (`rank P = 1 ≠ 2 = rank Q`, `P ≠ 1 - Q`)
satisfying every hypothesis of `harris_mobius_defect_identity`. -/
theorem harris_unequal_rank_witness :
    Matrix.trace harrisP3 ≠ Matrix.trace harrisQ3 ∧
    harrisP3 ≠ 1 - harrisQ3 ∧
    star (harrisQ3 - star harrisA3 * harrisS3) * harrisDRInv3 *
        (harrisQ3 - star harrisA3 * harrisS3) -
      star (harrisS3 - harrisA3) * harrisDLInv3 * (harrisS3 - harrisA3) =
      harrisRightDefect harrisQ3 harrisS3 := by
  have htr : Matrix.trace harrisP3 ≠ Matrix.trace harrisQ3 := by
    simp [harrisP3, harrisQ3, Matrix.trace, Fin.sum_univ_three]
  have hne : harrisP3 ≠ 1 - harrisQ3 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 0) h
    simp [harrisP3, harrisQ3] at h00
  have hP : IsStarProjection harrisP3 := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harrisP3, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harrisP3]
  have hQ : IsStarProjection harrisQ3 := by
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harrisQ3, Matrix.mul_apply, Fin.sum_univ_three]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [harrisQ3]
  have hPA : harrisP3 * harrisA3 = harrisA3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisP3, harrisA3, Matrix.mul_apply, Fin.sum_univ_three]
  have hAQ : harrisA3 * harrisQ3 = harrisA3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisA3, harrisQ3, Matrix.mul_apply, Fin.sum_univ_three]
  have hPS : harrisP3 * harrisS3 = harrisS3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisP3, harrisS3, Matrix.mul_apply, Fin.sum_univ_three]
  have hstarA : star harrisA3 = !![0, 0, 0; (1 / 2 : ℂ), 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [harrisA3]
  have hΔL_left : harrisDLInv3 * (harrisP3 - harrisA3 * star harrisA3) = harrisP3 := by
    rw [hstarA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDLInv3, harrisP3, harrisA3, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hΔL_right : (harrisP3 - harrisA3 * star harrisA3) * harrisDLInv3 = harrisP3 := by
    rw [hstarA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDLInv3, harrisP3, harrisA3, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hΔLP : harrisDLInv3 * harrisP3 = harrisDLInv3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDLInv3, harrisP3, Matrix.mul_apply, Fin.sum_univ_three]
  have hΔR_left : harrisDRInv3 * (harrisQ3 - star harrisA3 * harrisA3) = harrisQ3 := by
    rw [hstarA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDRInv3, harrisQ3, harrisA3, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hΔR_right : (harrisQ3 - star harrisA3 * harrisA3) * harrisDRInv3 = harrisQ3 := by
    rw [hstarA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDRInv3, harrisQ3, harrisA3, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hQΔR : harrisQ3 * harrisDRInv3 = harrisDRInv3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisQ3, harrisDRInv3, Matrix.mul_apply, Fin.sum_univ_three]
  have hΔRQ : harrisDRInv3 * harrisQ3 = harrisDRInv3 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [harrisDRInv3, harrisQ3, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨htr, hne, harris_mobius_defect_identity hP hQ hPA hAQ hPS
    hΔL_left hΔL_right hΔLP hΔR_left hΔR_right hQΔR hΔRQ⟩

/-- **OpenGauss T16 Witness (`Matrix (Fin 3) (Fin 3) ℂ`):** Explicit non-commuting `3 × 3` matrices. -/
theorem mat3_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  let B : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 0, 0, 0; 0, 0, 0]
  refine ⟨A, B, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h01

end HarrisUnequalRankWitness

end LivsicPotapovDuality

section OperatorSpectralGapSeparation

open InfoGeometry.Analysis.DarbouxCrumDeSitterAndSpectralGap
open InfoGeometry.OperatorAlgebra.LongoModularCuttingBridge

private lemma abs_lamBoundedNoGap_le (n : ℕ) :
    ‖(lamBoundedNoGap n : ℂ)‖ ≤ Real.exp 1 := by
  have hb := lamBoundedNoGap_bounds n
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  exact hb.2

private lemma abs_lamBoundedNoGap_inv_le (n : ℕ) :
    ‖((lamBoundedNoGap n)⁻¹ : ℂ)‖ ≤ 1 := by
  have hb := lamBoundedNoGap_bounds n
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ lamBoundedNoGap n)]
  exact inv_le_one_of_one_le₀ hb.1

private lemma abs_modularUpsilon_lamBoundedNoGap_le (n : ℕ) :
    ‖(modularUpsilon (lamBoundedNoGap n) : ℂ)‖ ≤ 1 := by
  have hb := lamBoundedNoGap_bounds n
  have h1p : 0 < 1 + lamBoundedNoGap n := by linarith
  have hnn : 0 ≤ modularUpsilon (lamBoundedNoGap n) := by
    unfold modularUpsilon
    exact sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnn]
  unfold modularUpsilon
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor
  · rw [le_div_iff₀ h1p]; linarith
  · rw [div_le_one h1p]; linarith

private lemma abs_cayleyBounded_le (n : ℕ) :
    ‖(((1 - lamBoundedNoGap n) / (1 + lamBoundedNoGap n) : ℝ) : ℂ)‖ ≤ 1 := by
  have hb := lamBoundedNoGap_bounds n
  have h1p : 0 < 1 + lamBoundedNoGap n := by linarith
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor
  · rw [le_div_iff₀ h1p]; linarith
  · rw [div_le_one h1p]; linarith

/-- Witness 1 (`OperatorSpectralGapSeparation`, E9):
On `L2Pair`, the bounded invertible modular operator `Δ₁` built from `lamBoundedNoGap`
has `IsUnit Δ₁`, satisfies the Cayley relation `B₁ * (1 + Δ₁) = 1 - Δ₁` (and `(1 + B₁) * Δ₁ = 1 - B₁`
via `modularImpedance_cayley_iff`) and `(1 - Δ₁)^2 = Υ₁ * (1 + Δ₁)^2` with `Υ₁ = B₁^2`,
yet `¬ IsUnit Υ₁` despite all diagonal entries being strictly positive. -/
theorem bounded_invertible_modular_no_gap_witness :
    ∃ (Δ₁ B₁ Υ₁ : L2Pair →L[ℂ] L2Pair),
      IsUnit Δ₁ ∧
      ‖B₁‖ ≤ 1 ∧
      B₁ * (1 + Δ₁) = 1 - Δ₁ ∧
      (1 + B₁) * Δ₁ = 1 - B₁ ∧
      B₁ ^ 2 = Υ₁ ∧
      (1 - Δ₁) ^ 2 = Υ₁ * (1 + Δ₁) ^ 2 ∧
      ¬ IsUnit Υ₁ := by
  let dSeq := diagL2Seq (fun n => (lamBoundedNoGap n : ℂ)) (Real.exp 1)
    (Real.exp_pos 1).le abs_lamBoundedNoGap_le
  let dInvSeq := diagL2Seq (fun n => ((lamBoundedNoGap n)⁻¹ : ℂ)) 1 (by norm_num)
    abs_lamBoundedNoGap_inv_le
  let bSeq := diagL2Seq (fun n => (((1 - lamBoundedNoGap n) / (1 + lamBoundedNoGap n) : ℝ) : ℂ))
    1 (by norm_num) abs_cayleyBounded_le
  let uSeq := diagL2Seq (fun n => (modularUpsilon (lamBoundedNoGap n) : ℂ)) 1 (by norm_num)
    abs_modularUpsilon_lamBoundedNoGap_le
  let Δ₁ : L2Pair →L[ℂ] L2Pair := block2Op dSeq 0 0 dSeq
  let Δ₁Inv : L2Pair →L[ℂ] L2Pair := block2Op dInvSeq 0 0 dInvSeq
  let B₁ : L2Pair →L[ℂ] L2Pair := block2Op bSeq 0 0 bSeq
  let Υ₁ : L2Pair →L[ℂ] L2Pair := block2Op uSeq 0 0 uSeq
  have hd_mul : dSeq * dInvSeq = 1 := by
    ext x n
    have hpos : (lamBoundedNoGap n : ℂ) ≠ 0 := by
      exact_mod_cast (show lamBoundedNoGap n ≠ 0 by linarith [(lamBoundedNoGap_bounds n).1])
    change dSeq (dInvSeq x) n = x n
    rw [diagL2Seq_apply, diagL2Seq_apply, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
  have hdInv_mul : dInvSeq * dSeq = 1 := by
    ext x n
    have hpos : (lamBoundedNoGap n : ℂ) ≠ 0 := by
      exact_mod_cast (show lamBoundedNoGap n ≠ 0 by linarith [(lamBoundedNoGap_bounds n).1])
    change dInvSeq (dSeq x) n = x n
    rw [diagL2Seq_apply, diagL2Seq_apply, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  have hΔ_unit : IsUnit Δ₁ := by
    refine ⟨⟨Δ₁, Δ₁Inv, ?_, ?_⟩, rfl⟩
    · simp only [Δ₁, Δ₁Inv, block2Op_mul, mul_zero, zero_mul, add_zero, zero_add, hd_mul,
        block2Op_one]
    · simp only [Δ₁, Δ₁Inv, block2Op_mul, mul_zero, zero_mul, add_zero, zero_add, hdInv_mul,
        block2Op_one]
  have hB_norm : ‖B₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound B₁ (by norm_num) fun v => ?_
    have hbSeq_norm : ‖bSeq‖ ≤ 1 := diagL2Seq_norm_le _ _ _ _
    have hsq : ‖B₁ v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
      rw [one_mul, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have hf : WithLp.fst (B₁ v) = bSeq (WithLp.fst v) := by
        change (WithLp.ofLp (B₁ v)).fst = bSeq (WithLp.ofLp v).fst
        rw [block2Op_fst]
        simp
      have hs : WithLp.snd (B₁ v) = bSeq (WithLp.snd v) := by
        change (WithLp.ofLp (B₁ v)).snd = bSeq (WithLp.ofLp v).snd
        rw [block2Op_snd]
        simp
      rw [hf, hs]
      have h1 : ‖bSeq (WithLp.fst v)‖ ≤ ‖WithLp.fst v‖ := by
        simpa using (bSeq.le_opNorm (WithLp.fst v)).trans
          (mul_le_mul_of_nonneg_right hbSeq_norm (norm_nonneg _))
      have h2 : ‖bSeq (WithLp.snd v)‖ ≤ ‖WithLp.snd v‖ := by
        simpa using (bSeq.le_opNorm (WithLp.snd v)).trans
          (mul_le_mul_of_nonneg_right hbSeq_norm (norm_nonneg _))
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (pow_le_pow_left₀ (norm_nonneg _) h2 2)
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle
  have hcay : B₁ * (1 + Δ₁) = 1 - Δ₁ := by
    ext1 v
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · have h1p : (1 + (lamBoundedNoGap n : ℂ)) ≠ 0 := by
        exact_mod_cast (show 1 + lamBoundedNoGap n ≠ 0 by linarith [(lamBoundedNoGap_bounds n).1])
      change (B₁ (v + Δ₁ v)).ofLp.fst n = (v - Δ₁ v).ofLp.fst n
      simp only [B₁, Δ₁, block2Op_fst, zero_apply, add_zero, WithLp.ofLp_add, WithLp.ofLp_sub,
        Prod.fst_add, Prod.fst_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
        bSeq, dSeq, diagL2Seq_apply]
      push_cast
      field_simp [h1p]
    · have h1p : (1 + (lamBoundedNoGap n : ℂ)) ≠ 0 := by
        exact_mod_cast (show 1 + lamBoundedNoGap n ≠ 0 by linarith [(lamBoundedNoGap_bounds n).1])
      change (B₁ (v + Δ₁ v)).ofLp.snd n = (v - Δ₁ v).ofLp.snd n
      simp only [B₁, Δ₁, block2Op_snd, zero_apply, zero_add, WithLp.ofLp_add, WithLp.ofLp_sub,
        Prod.snd_add, Prod.snd_sub, lp.coeFn_add, lp.coeFn_sub, Pi.add_apply, Pi.sub_apply,
        bSeq, dSeq, diagL2Seq_apply]
      push_cast
      field_simp [h1p]
  have hcay2 : (1 + B₁) * Δ₁ = 1 - B₁ :=
    (modularImpedance_cayley_iff B₁ Δ₁).mp hcay
  have hBsq : B₁ ^ 2 = Υ₁ := by
    rw [sq]
    ext1 v
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · change (B₁ (B₁ v)).ofLp.fst n = (Υ₁ v).ofLp.fst n
      simp only [B₁, Υ₁, block2Op_fst, zero_apply, add_zero, bSeq, uSeq,
        diagL2Seq_apply, modularUpsilon]
      push_cast
      ring
    · change (B₁ (B₁ v)).ofLp.snd n = (Υ₁ v).ofLp.snd n
      simp only [B₁, Υ₁, block2Op_snd, zero_apply, zero_add, bSeq, uSeq,
        diagL2Seq_apply, modularUpsilon]
      push_cast
      ring
  have hcomm : B₁ * (1 + Δ₁) = (1 + Δ₁) * B₁ := by
    ext1 v
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · change (B₁ (v + Δ₁ v)).ofLp.fst n = (B₁ v + Δ₁ (B₁ v)).ofLp.fst n
      simp only [B₁, Δ₁, block2Op_fst, zero_apply, add_zero, WithLp.ofLp_add, Prod.fst_add,
        lp.coeFn_add, Pi.add_apply, bSeq, dSeq, diagL2Seq_apply]
      ring
    · change (B₁ (v + Δ₁ v)).ofLp.snd n = (B₁ v + Δ₁ (B₁ v)).ofLp.snd n
      simp only [B₁, Δ₁, block2Op_snd, zero_apply, zero_add, WithLp.ofLp_add, Prod.snd_add,
        lp.coeFn_add, Pi.add_apply, bSeq, dSeq, diagL2Seq_apply]
      ring
  have hquad : (1 - Δ₁) ^ 2 = Υ₁ * (1 + Δ₁) ^ 2 := by
    calc (1 - Δ₁) ^ 2 = (B₁ * (1 + Δ₁)) * (B₁ * (1 + Δ₁)) := by rw [← hcay, sq]
      _ = B₁ * ((1 + Δ₁) * B₁) * (1 + Δ₁) := by noncomm_ring
      _ = B₁ * (B₁ * (1 + Δ₁)) * (1 + Δ₁) := by rw [hcomm]
      _ = B₁ ^ 2 * (1 + Δ₁) ^ 2 := by noncomm_ring
      _ = Υ₁ * (1 + Δ₁) ^ 2 := by rw [hBsq]
  have hΥ_not_unit : ¬ IsUnit Υ₁ := by
    rintro ⟨u, hu⟩
    let V : L2Pair →L[ℂ] L2Pair := ↑(u⁻¹)
    have hVU : V * Υ₁ = 1 := by
      rw [← hu]
      exact Units.inv_mul u
    have hε : 0 < (‖V‖ + 1)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨n, hn⟩ := modularUpsilon_lamBoundedNoGap_tendsto_zero (‖V‖ + 1)⁻¹ hε
    let eₙ : L2Pair := WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0)
    have he_norm : ‖eₙ‖ = 1 := by
      have hsq : ‖eₙ‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hf : ‖WithLp.fst eₙ‖ = 1 := l2Seq_single_norm n
        have hs : ‖WithLp.snd eₙ‖ = 0 := by simp [eₙ]
        rw [hf, hs]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hΥe : Υ₁ eₙ = (modularUpsilon (lamBoundedNoGap n) : ℂ) • eₙ := by
      have hsingle : ∀ k : ℕ, (lp.single 2 n (1 : ℂ) : L2Seq) k = if k = n then (1 : ℂ) else 0 := by
        intro k
        rw [lp.single_apply, Pi.single_apply]
      refine l2Pair_ext (fun k => ?_) (fun k => ?_)
      · simp only [Υ₁, block2Op_fst, zero_apply, add_zero, uSeq, diagL2Seq_apply]
        change (modularUpsilon (lamBoundedNoGap k) : ℂ) * (lp.single 2 n (1 : ℂ) : L2Seq) k =
          (modularUpsilon (lamBoundedNoGap n) : ℂ) * (lp.single 2 n (1 : ℂ) : L2Seq) k
        rw [hsingle]
        by_cases hk : k = n <;> simp [hk]
      · change (block2Op uSeq 0 0 uSeq eₙ).ofLp.snd k =
          ((modularUpsilon (lamBoundedNoGap n) : ℂ) • eₙ).ofLp.snd k
        rw [block2Op_snd]
        change ((0 : L2Seq →L[ℂ] L2Seq) (lp.single 2 n (1 : ℂ)) + uSeq (0 : L2Seq)) k =
          (modularUpsilon (lamBoundedNoGap n) : ℂ) * (0 : L2Seq) k
        simp
    have h1 : (1 : ℝ) = modularUpsilon (lamBoundedNoGap n) * ‖V eₙ‖ := by
      have hVe : V (Υ₁ eₙ) = eₙ := by
        change (V * Υ₁) eₙ = eₙ
        rw [hVU]
        rfl
      have hnorm : ‖eₙ‖ = ‖V (Υ₁ eₙ)‖ := congrArg norm hVe.symm
      rw [he_norm, hΥe, map_smul, norm_smul, Complex.norm_real] at hnorm
      have hnn : 0 ≤ modularUpsilon (lamBoundedNoGap n) := by
        unfold modularUpsilon; exact sq_nonneg _
      rwa [Real.norm_of_nonneg hnn] at hnorm
    have hle : modularUpsilon (lamBoundedNoGap n) * ‖V eₙ‖ ≤
        modularUpsilon (lamBoundedNoGap n) * ‖V‖ := by
      refine mul_le_mul_of_nonneg_left ?_ (by unfold modularUpsilon; exact sq_nonneg _)
      have hV := V.le_opNorm eₙ
      rwa [he_norm, mul_one] at hV
    have hlt : modularUpsilon (lamBoundedNoGap n) * ‖V‖ < 1 := by
      have h1lt : modularUpsilon (lamBoundedNoGap n) * ‖V‖ ≤
          modularUpsilon (lamBoundedNoGap n) * (‖V‖ + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by unfold modularUpsilon; exact sq_nonneg _)
      have h2lt : modularUpsilon (lamBoundedNoGap n) * (‖V‖ + 1) < (‖V‖ + 1)⁻¹ * (‖V‖ + 1) :=
        mul_lt_mul_of_pos_right hn (by positivity)
      rw [inv_mul_cancel₀ (by positivity)] at h2lt
      exact h1lt.trans_lt h2lt
    linarith
  exact ⟨Δ₁, B₁, Υ₁, hΔ_unit, hB_norm, hcay, hcay2, hBsq, hquad, hΥ_not_unit⟩

private lemma real_abs_tanh_lt_one (x : ℝ) : |Real.tanh x| < 1 := by
  rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have hsq : Real.sinh x ^ 2 < Real.cosh x ^ 2 := by
    linarith [Real.cosh_sq_sub_sinh_sq x]
  have habs : |Real.sinh x| < Real.cosh x := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hc.le] at h1
  rw [abs_lt] at habs
  constructor
  · rw [lt_div_iff₀ hc]; linarith
  · rw [div_lt_one hc]; linarith

private lemma real_tanh_half_ne_zero : Real.tanh (1 / 2 : ℝ) ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hc : Real.cosh (1 / 2 : ℝ) ≠ 0 := (Real.cosh_pos _).ne'
  have hlt : Real.exp (-(1 / 2 : ℝ)) < Real.exp (1 / 2 : ℝ) :=
    Real.exp_lt_exp.mpr (by norm_num)
  exact div_ne_zero (div_ne_zero (by linarith) (by norm_num)) hc

private lemma abs_sechGapped_le (n : ℕ) :
    ‖((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ)‖ ≤ (Real.cosh (1 / 2))⁻¹ := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (1 / 2 : ℝ) ≤ ((n : ℝ) + 1) / 2 := by linarith
  have hc1 : 0 < Real.cosh (1 / 2) := Real.cosh_pos _
  have hcle : Real.cosh (1 / 2) ≤ Real.cosh (((n : ℝ) + 1) / 2) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact h1
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  exact inv_anti₀ hc1 hcle

private lemma abs_tanhGapped_le (n : ℕ) :
    ‖(-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)‖ ≤ 1 := by
  simp only [norm_neg, Complex.norm_real, Real.norm_eq_abs]
  exact (real_abs_tanh_lt_one _).le

private lemma abs_modularUpsilon_lamGapped_le (n : ℕ) :
    ‖(modularUpsilon (lamGappedUnbounded n) : ℂ)‖ ≤ 1 := by
  have hnn : 0 ≤ modularUpsilon (lamGappedUnbounded n) := by
    unfold modularUpsilon; exact sq_nonneg _
  rw [Complex.norm_real, Real.norm_of_nonneg hnn, lamGappedUnbounded, modularUpsilon_exp]
  have hlt := real_abs_tanh_lt_one (((n : ℝ) + 1) / 2)
  rw [abs_lt] at hlt
  nlinarith [hlt.1, hlt.2]

private lemma abs_modularUpsilon_lamGapped_inv_le (n : ℕ) :
    ‖((modularUpsilon (lamGappedUnbounded n))⁻¹ : ℂ)‖ ≤ (Real.tanh (1 / 2) ^ 2)⁻¹ := by
  have hgap : 0 < Real.tanh (1 / 2) ^ 2 := sq_pos_of_ne_zero real_tanh_half_ne_zero
  have hge := modularUpsilon_lamGappedUnbounded_ge n
  have hnn : 0 ≤ modularUpsilon (lamGappedUnbounded n) := hgap.le.trans hge
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg hnn]
  exact inv_anti₀ hgap hge

/-- Witness 2 (`OperatorSpectralGapSeparation`, E9):
On `L2Pair`, the gapped hyperbolic spectrum `lamGappedUnbounded n = exp(n+1)` produces bounded
operators `A₂` (sech) and `B₂` (tanh) with `‖A₂‖ ≤ (cosh(1/2))⁻¹ < 1`, `A₂^2 + B₂^2 = 1`,
`B₂^2 = Υ₂`, `IsUnit Υ₂`, and the mode-wise Cayley bridge via `modularImpedance_cayley_iff`,
while NO bounded operator `T : L2Pair →L[ℂ] L2Pair` can realize the eigenvalues `lamGappedUnbounded`. -/
theorem modular_gap_unbounded_generator_witness :
    ∃ (A₂ B₂ Υ₂ : L2Pair →L[ℂ] L2Pair),
      ‖A₂‖ ≤ (Real.cosh (1 / 2))⁻¹ ∧
      (Real.cosh (1 / 2 : ℝ))⁻¹ < 1 ∧
      A₂ ^ 2 + B₂ ^ 2 = 1 ∧
      B₂ ^ 2 = Υ₂ ∧
      IsUnit Υ₂ ∧
      (∀ n : ℕ, ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (1 + (lamGappedUnbounded n : ℂ)) =
          1 - (lamGappedUnbounded n : ℂ)) ∧
        ((1 + (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)) * (lamGappedUnbounded n : ℂ) =
          1 - (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ))) ∧
      ¬ ∃ T : L2Pair →L[ℂ] L2Pair,
        ∀ n : ℕ, T (WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0)) =
          (lamGappedUnbounded n : ℂ) • WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0) := by
  have hcosh_gt : 1 < Real.cosh (1 / 2 : ℝ) := Real.one_lt_cosh.mpr (by norm_num)
  have hsech_lt : (Real.cosh (1 / 2 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hcosh_gt
  have hsech_nn : 0 ≤ (Real.cosh (1 / 2 : ℝ))⁻¹ := (inv_pos.mpr (Real.cosh_pos _)).le
  let aSeq := diagL2Seq (fun n => ((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ))
    (Real.cosh (1 / 2))⁻¹ hsech_nn abs_sechGapped_le
  let bSeq := diagL2Seq (fun n => (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)) 1 (by norm_num)
    abs_tanhGapped_le
  let uSeq := diagL2Seq (fun n => (modularUpsilon (lamGappedUnbounded n) : ℂ)) 1 (by norm_num)
    abs_modularUpsilon_lamGapped_le
  have htanh_sq_nn : 0 ≤ (Real.tanh (1 / 2) ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  let uInvSeq := diagL2Seq (fun n => ((modularUpsilon (lamGappedUnbounded n))⁻¹ : ℂ))
    (Real.tanh (1 / 2) ^ 2)⁻¹ htanh_sq_nn abs_modularUpsilon_lamGapped_inv_le
  let A₂ : L2Pair →L[ℂ] L2Pair := block2Op aSeq 0 0 aSeq
  let B₂ : L2Pair →L[ℂ] L2Pair := block2Op bSeq 0 0 bSeq
  let Υ₂ : L2Pair →L[ℂ] L2Pair := block2Op uSeq 0 0 uSeq
  let Υ₂Inv : L2Pair →L[ℂ] L2Pair := block2Op uInvSeq 0 0 uInvSeq
  have hA_norm : ‖A₂‖ ≤ (Real.cosh (1 / 2))⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound A₂ hsech_nn fun v => ?_
    have haSeq_norm : ‖aSeq‖ ≤ (Real.cosh (1 / 2))⁻¹ := diagL2Seq_norm_le _ _ _ _
    have hsq : ‖A₂ v‖ ^ 2 ≤ ((Real.cosh (1 / 2))⁻¹ * ‖v‖) ^ 2 := by
      rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      have hf : WithLp.fst (A₂ v) = aSeq (WithLp.fst v) := by
        change (WithLp.ofLp (A₂ v)).fst = aSeq (WithLp.ofLp v).fst
        rw [block2Op_fst]
        simp
      have hs : WithLp.snd (A₂ v) = aSeq (WithLp.snd v) := by
        change (WithLp.ofLp (A₂ v)).snd = aSeq (WithLp.ofLp v).snd
        rw [block2Op_snd]
        simp
      rw [hf, hs]
      have h1 : ‖aSeq (WithLp.fst v)‖ ≤ (Real.cosh (1 / 2))⁻¹ * ‖WithLp.fst v‖ :=
        (aSeq.le_opNorm (WithLp.fst v)).trans
          (mul_le_mul_of_nonneg_right haSeq_norm (norm_nonneg _))
      have h2 : ‖aSeq (WithLp.snd v)‖ ≤ (Real.cosh (1 / 2))⁻¹ * ‖WithLp.snd v‖ :=
        (aSeq.le_opNorm (WithLp.snd v)).trans
          (mul_le_mul_of_nonneg_right haSeq_norm (norm_nonneg _))
      have h1s := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h2s := pow_le_pow_left₀ (norm_nonneg _) h2 2
      rw [mul_pow] at h1s h2s
      nlinarith
    have hle := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hle
  have hpyth : A₂ ^ 2 + B₂ ^ 2 = 1 := by
    rw [sq, sq]
    ext1 v
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · have hid : (Real.cosh (((n : ℝ) + 1) / 2))⁻¹ ^ 2 + (-Real.tanh (((n : ℝ) + 1) / 2)) ^ 2 = 1 := by
        rw [neg_sq, Real.tanh_eq_sinh_div_cosh]
        have hc : Real.cosh (((n : ℝ) + 1) / 2) ≠ 0 := (Real.cosh_pos _).ne'
        have hch := Real.cosh_sq_sub_sinh_sq (((n : ℝ) + 1) / 2)
        field_simp [hc]
        linarith
      have hidC : (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) ^ 2 +
          ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2)) = 1 := by
        exact_mod_cast hid
      change (A₂ (A₂ v) + B₂ (B₂ v)).ofLp.fst n = (WithLp.ofLp v).fst n
      simp only [WithLp.ofLp_add, Prod.fst_add, lp.coeFn_add, Pi.add_apply, A₂, B₂,
        block2Op_fst, zero_apply, add_zero, aSeq, bSeq, diagL2Seq_apply]
      calc (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) *
            (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) * (WithLp.ofLp v).fst n)) +
          (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) *
            ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (WithLp.ofLp v).fst n)
          = ((((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) ^ 2) +
              ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2)) * (WithLp.ofLp v).fst n := by ring
        _ = (WithLp.ofLp v).fst n := by rw [hidC, one_mul]
    · have hid : (Real.cosh (((n : ℝ) + 1) / 2))⁻¹ ^ 2 + (-Real.tanh (((n : ℝ) + 1) / 2)) ^ 2 = 1 := by
        rw [neg_sq, Real.tanh_eq_sinh_div_cosh]
        have hc : Real.cosh (((n : ℝ) + 1) / 2) ≠ 0 := (Real.cosh_pos _).ne'
        have hch := Real.cosh_sq_sub_sinh_sq (((n : ℝ) + 1) / 2)
        field_simp [hc]
        linarith
      have hidC : (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) ^ 2 +
          ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2)) = 1 := by
        exact_mod_cast hid
      change (A₂ (A₂ v) + B₂ (B₂ v)).ofLp.snd n = (WithLp.ofLp v).snd n
      simp only [WithLp.ofLp_add, Prod.snd_add, lp.coeFn_add, Pi.add_apply, A₂, B₂,
        block2Op_snd, zero_apply, zero_add, aSeq, bSeq, diagL2Seq_apply]
      calc (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) *
            (((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) * (WithLp.ofLp v).snd n)) +
          (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) *
            ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (WithLp.ofLp v).snd n)
          = ((((Real.cosh (((n : ℝ) + 1) / 2))⁻¹ : ℂ) ^ 2) +
              ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2)) * (WithLp.ofLp v).snd n := by ring
        _ = (WithLp.ofLp v).snd n := by rw [hidC, one_mul]
  have hBsq : B₂ ^ 2 = Υ₂ := by
    rw [sq]
    ext1 v
    refine l2Pair_ext (fun n => ?_) (fun n => ?_)
    · have hid : (-Real.tanh (((n : ℝ) + 1) / 2)) ^ 2 = modularUpsilon (lamGappedUnbounded n) := by
        rw [neg_sq, lamGappedUnbounded, modularUpsilon_exp]
      have hidC : (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2 =
          (modularUpsilon (lamGappedUnbounded n) : ℂ) := by
        exact_mod_cast hid
      change (B₂ (B₂ v)).ofLp.fst n = (Υ₂ v).ofLp.fst n
      simp only [B₂, Υ₂, block2Op_fst, zero_apply, add_zero, bSeq, uSeq,
        diagL2Seq_apply]
      calc (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) *
            ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (WithLp.ofLp v).fst n)
          = (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2 * (WithLp.ofLp v).fst n := by ring
        _ = (modularUpsilon (lamGappedUnbounded n) : ℂ) * (WithLp.ofLp v).fst n := by rw [hidC]
    · have hid : (-Real.tanh (((n : ℝ) + 1) / 2)) ^ 2 = modularUpsilon (lamGappedUnbounded n) := by
        rw [neg_sq, lamGappedUnbounded, modularUpsilon_exp]
      have hidC : (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2 =
          (modularUpsilon (lamGappedUnbounded n) : ℂ) := by
        exact_mod_cast hid
      change (B₂ (B₂ v)).ofLp.snd n = (Υ₂ v).ofLp.snd n
      simp only [B₂, Υ₂, block2Op_snd, zero_apply, zero_add, bSeq, uSeq,
        diagL2Seq_apply]
      calc (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) *
            ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (WithLp.ofLp v).snd n)
          = (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) ^ 2 * (WithLp.ofLp v).snd n := by ring
        _ = (modularUpsilon (lamGappedUnbounded n) : ℂ) * (WithLp.ofLp v).snd n := by rw [hidC]
  have hΥ_unit : IsUnit Υ₂ := by
    have hu_mul : uSeq * uInvSeq = 1 := by
      ext x n
      have hpos : (modularUpsilon (lamGappedUnbounded n) : ℂ) ≠ 0 := by
        have hgap : 0 < Real.tanh (1 / 2) ^ 2 := sq_pos_of_ne_zero real_tanh_half_ne_zero
        exact_mod_cast (hgap.trans_le (modularUpsilon_lamGappedUnbounded_ge n)).ne'
      change uSeq (uInvSeq x) n = x n
      rw [diagL2Seq_apply, diagL2Seq_apply, ← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    have huInv_mul : uInvSeq * uSeq = 1 := by
      ext x n
      have hpos : (modularUpsilon (lamGappedUnbounded n) : ℂ) ≠ 0 := by
        have hgap : 0 < Real.tanh (1 / 2) ^ 2 := sq_pos_of_ne_zero real_tanh_half_ne_zero
        exact_mod_cast (hgap.trans_le (modularUpsilon_lamGappedUnbounded_ge n)).ne'
      change uInvSeq (uSeq x) n = x n
      rw [diagL2Seq_apply, diagL2Seq_apply, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
    refine ⟨⟨Υ₂, Υ₂Inv, ?_, ?_⟩, rfl⟩
    · simp only [Υ₂, Υ₂Inv, block2Op_mul, mul_zero, zero_mul, add_zero, zero_add, hu_mul,
        block2Op_one]
    · simp only [Υ₂, Υ₂Inv, block2Op_mul, mul_zero, zero_mul, add_zero, zero_add, huInv_mul,
        block2Op_one]
  have hcay_mode : ∀ n : ℕ,
      ((-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (1 + (lamGappedUnbounded n : ℂ)) =
        1 - (lamGappedUnbounded n : ℂ)) ∧
      ((1 + (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)) * (lamGappedUnbounded n : ℂ) =
        1 - (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)) := by
    intro n
    have hreal : (-Real.tanh (((n : ℝ) + 1) / 2)) * (1 + lamGappedUnbounded n) =
        1 - lamGappedUnbounded n := by
      rw [lamGappedUnbounded, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      set x : ℝ := (n : ℝ) + 1
      have hadd : Real.exp (x / 2) + Real.exp (-(x / 2)) ≠ 0 := by positivity
      have hmul : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
        rw [← Real.exp_add]; ring_nf
      have hmul_neg : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      field_simp [hadd]
      have h1 : Real.exp (-(x / 2)) * Real.exp x = Real.exp (x / 2) := by
        rw [← hmul, ← mul_assoc, mul_comm (Real.exp (-(x / 2))), hmul_neg, one_mul]
      calc -((Real.exp (x / 2) - Real.exp (-(x / 2))) * (1 + Real.exp x))
          = -Real.exp (x / 2) - Real.exp (x / 2) * Real.exp x + Real.exp (-(x / 2)) +
              Real.exp (-(x / 2)) * Real.exp x := by ring
        _ = -Real.exp (x / 2) - Real.exp (x / 2) * Real.exp x + Real.exp (-(x / 2)) +
              Real.exp (x / 2) := by rw [h1]
        _ = (Real.exp (x / 2) + Real.exp (-(x / 2))) * (1 - Real.exp x) := by
              rw [← h1]; ring
    have h1 : (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ) * (1 + (lamGappedUnbounded n : ℂ)) =
        1 - (lamGappedUnbounded n : ℂ) := by
      exact_mod_cast hreal
    exact ⟨h1, (modularImpedance_cayley_iff (-Real.tanh (((n : ℝ) + 1) / 2) : ℂ)
      (lamGappedUnbounded n : ℂ)).mp h1⟩
  have hunbdd : ¬ ∃ T : L2Pair →L[ℂ] L2Pair,
      ∀ n : ℕ, T (WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0)) =
        (lamGappedUnbounded n : ℂ) • WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0) := by
    rintro ⟨T, hT⟩
    obtain ⟨n, hn⟩ := lamGappedUnbounded_unbounded ‖T‖
    let eₙ : L2Pair := WithLp.toLp 2 (lp.single 2 n (1 : ℂ), 0)
    have he_norm : ‖eₙ‖ = 1 := by
      have hsq : ‖eₙ‖ ^ 2 = 1 ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        have hf : ‖WithLp.fst eₙ‖ = 1 := l2Seq_single_norm n
        have hs : ‖WithLp.snd eₙ‖ = 0 := by simp [eₙ]
        rw [hf, hs]
        norm_num
      exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
    have hle : ‖T eₙ‖ ≤ ‖T‖ := by
      have h := T.le_opNorm eₙ
      rwa [he_norm, mul_one] at h
    have hTe : ‖T eₙ‖ = lamGappedUnbounded n := by
      rw [hT n, norm_smul, he_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by rw [lamGappedUnbounded]; positivity)]
    linarith
  exact ⟨A₂, B₂, Υ₂, hA_norm, hsech_lt, hpyth, hBsq, hΥ_unit, hcay_mode, hunbdd⟩

end OperatorSpectralGapSeparation

section DeSitterScarfAndSignFixes

/-- **de Sitter $\mathrm{dS}_d$ Scarf Reflectionless Parity (E9):**
`cos(π (l + (d - 2)/2)) = 0 ↔ Odd d`. -/
theorem deSitter_scarf_reflectionless_iff_odd (l d : ℕ) :
    Real.cos (Real.pi * ((l : ℝ) + ((d : ℝ) - 2) / 2)) = 0 ↔ Odd d := by
  constructor
  · intro hcos
    by_contra hnot
    rw [Nat.not_odd_iff_even] at hnot
    rcases hnot with ⟨k, hk⟩
    subst hk
    rcases k with _ | k
    · have heq : Real.pi * ((l : ℝ) + ((((0 + 0 : ℕ) : ℝ) - 2) / 2)) =
          (l : ℕ) * Real.pi - Real.pi := by
        simp only [Nat.cast_zero, add_zero, zero_sub]
        ring
      rw [heq, Real.cos_nat_mul_pi_sub, Real.cos_pi] at hcos
      have hne : (-1 : ℝ) ^ l ≠ 0 := pow_ne_zero l (by norm_num)
      exact hne (by linarith)
    · have heq : Real.pi * ((l : ℝ) + ((((k + 1 + (k + 1) : ℕ) : ℝ) - 2) / 2)) =
          ((l + k : ℕ) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [heq, Real.cos_nat_mul_pi] at hcos
      exact pow_ne_zero (l + k) (by norm_num) hcos
  · rintro ⟨k, rfl⟩
    have heq : Real.pi * ((l : ℝ) + ((((2 * k + 1 : ℕ) : ℝ) - 2) / 2)) =
        ((l + k : ℕ) : ℝ) * Real.pi - Real.pi / 2 := by
      push_cast
      ring
    rw [heq, Real.cos_nat_mul_pi_sub, Real.cos_pi_div_two, mul_zero]

/-- **de Sitter $\alpha$-vacuum non-Hadamard factor positivity (E9):**
`e^{-π ν} > 0` for all `ν : ℝ`, and `e^{-π ν} < 1` for `ν > 0`. -/
theorem deSitter_alpha_nonHadamard_pos (ν : ℝ) : 0 < Real.exp (-Real.pi * ν) :=
  Real.exp_pos _

theorem deSitter_alpha_nonHadamard_lt_one {ν : ℝ} (hν : 0 < ν) :
    Real.exp (-Real.pi * ν) < 1 := by
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr Real.pi_pos) hν

/-- **E8 Right-Evolution Derivative Sign Fix:**
For a unitary/invertible left propagator `U(s)` solving `∂_s U(s) = -i B(s) U(s)`,
its right-variable partner `R_right(s) = U₀ * L_inv(s)` satisfies
`∂_s R_right(s) = +i R_right(s) B(s)` (fixing the right-hand sign). -/
theorem right_evolution_deriv_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    {U L_inv B : ℝ → A} {U₀ : A} {s : ℝ} {dL : A}
    (hprod : ∀ x : ℝ, L_inv x * U x = 1)
    (hUR : U s * L_inv s = 1)
    (hU : HasDerivAt U (-(Complex.I • (B s * U s))) s)
    (hL : HasDerivAt L_inv dL s) :
    HasDerivAt (fun x => U₀ * L_inv x) (Complex.I • ((U₀ * L_inv s) * B s)) s := by
  have hzero : HasDerivAt (fun x => L_inv x * U x) 0 s := by
    have heq : (fun x => L_inv x * U x) = fun _ => (1 : A) := funext hprod
    rw [heq]
    exact hasDerivAt_const s (1 : A)
  have hmul := hL.mul hU
  have hd : dL * U s + L_inv s * (-(Complex.I • (B s * U s))) = 0 :=
    hmul.unique hzero
  have hdL : dL = Complex.I • (L_inv s * B s) := by
    have h1 : dL * U s = Complex.I • (L_inv s * B s * U s) := by
      have hsub : dL * U s = -(L_inv s * (-(Complex.I • (B s * U s)))) :=
        eq_neg_of_add_eq_zero_left hd
      rw [hsub, mul_neg, neg_neg, Algebra.mul_smul_comm, mul_assoc]
    calc dL = dL * (U s * L_inv s) := by rw [hUR, mul_one]
      _ = (dL * U s) * L_inv s := by rw [mul_assoc]
      _ = (Complex.I • (L_inv s * B s * U s)) * L_inv s := by rw [h1]
      _ = Complex.I • (L_inv s * B s * (U s * L_inv s)) := by
            rw [Algebra.smul_mul_assoc, mul_assoc (L_inv s * B s)]
      _ = Complex.I • (L_inv s * B s) := by rw [hUR, mul_one]
  rw [hdL] at hL
  have hR : HasDerivAt (fun x => U₀ * L_inv x) (0 * L_inv s + U₀ * (Complex.I • (L_inv s * B s))) s :=
    (hasDerivAt_const s U₀).mul hL
  simpa [zero_mul, zero_add, Algebra.mul_smul_comm, mul_assoc] using hR

/-- **E8 Feynman Resolvent `iε` Sign Orientation:**
In the Feynman convention `(-ω² + L - iε)⁻¹` (`ε > 0`), the imaginary part is strictly positive,
fixing the retarded/Feynman sign orientation (while `+ iε` gives strictly negative imaginary part). -/
theorem feynman_symbol_im_pos {ω L ε : ℝ} (hε : 0 < ε) :
    0 < (((((-ω ^ 2 + L : ℝ) : ℂ) - (ε : ℂ) * Complex.I)⁻¹).im) ∧
    (((((-ω ^ 2 + L : ℝ) : ℂ) + (ε : ℂ) * Complex.I)⁻¹).im) < 0 := by
  set a : ℝ := -ω ^ 2 + L
  have hdenom : 0 < a ^ 2 + ε ^ 2 := by positivity
  constructor
  · have h : (((a : ℂ) - (ε : ℂ) * Complex.I)⁻¹).im = ε / (a ^ 2 + ε ^ 2) := by
      have hz : ((a : ℂ) - (ε : ℂ) * Complex.I) = ⟨a, -ε⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.inv_im, Complex.normSq_mk]
      ring
    rw [h]
    exact div_pos hε hdenom
  · have h : (((a : ℂ) + (ε : ℂ) * Complex.I)⁻¹).im = -(ε / (a ^ 2 + ε ^ 2)) := by
      have hz : ((a : ℂ) + (ε : ℂ) * Complex.I) = ⟨a, ε⟩ := by
        apply Complex.ext <;> simp
      rw [hz, Complex.inv_im, Complex.normSq_mk]
      ring
    rw [h]
    exact neg_lt_zero.mpr (div_pos hε hdenom)

end DeSitterScarfAndSignFixes

section AvronSeilerSimonAndShale

/-- **Avron–Seiler–Simon Anticommutation Step (E9):**
For idempotents `P^2 = P, Q^2 = Q` with `D = P - Q` and `B = P + Q - 1`:
`D * B + B * D = 0`, `D^2 + B^2 = 1`, and for every `m : ℕ`,
`2 • (D^(2*m+1) - D^(2*m+3)) = D^(2*m+1) * B * B - B * (D^(2*m+1) * B)`. -/
theorem ass_commutator_step {A : Type*} [Ring A] {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q) (m : ℕ) :
    let D := P - Q
    let B := P + Q - 1
    D * B + B * D = 0 ∧
    D ^ 2 + B ^ 2 = 1 ∧
    (2 : ℕ) • (D ^ (2 * m + 1) - D ^ (2 * m + 3)) =
      (D ^ (2 * m + 1) * B) * B - B * (D ^ (2 * m + 1) * B) := by
  intro D B
  have hanti : D * B + B * D = 0 := by
    dsimp only [D, B]
    calc (P - Q) * (P + Q - 1) + (P + Q - 1) * (P - Q)
        = (P * P - P) + (P * P - P) - (Q * Q - Q) - (Q * Q - Q) := by noncomm_ring
      _ = 0 := by rw [hP, hQ]; noncomm_ring
  have hsum : D ^ 2 + B ^ 2 = 1 := by
    dsimp only [D, B]
    rw [sq, sq]
    calc (P - Q) * (P - Q) + (P + Q - 1) * (P + Q - 1)
        = 1 + 2 * (P * P - P) + 2 * (Q * Q - Q) := by noncomm_ring
      _ = 1 := by rw [hP, hQ]; noncomm_ring
  have hDB : D * B = -(B * D) := eq_neg_of_add_eq_zero_left hanti
  have hpow_anti : ∀ k : ℕ, D ^ (2 * k + 1) * B = -(B * D ^ (2 * k + 1)) := by
    intro k
    induction k with
    | zero => simpa using hDB
    | succ k ih =>
        have hexp : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
        rw [hexp]
        calc D ^ (2 * k + 1 + 2) * B
            = (D ^ (2 * k + 1) * (D * D)) * B := by rw [pow_add, pow_two]
          _ = D ^ (2 * k + 1) * D * (D * B) := by noncomm_ring
          _ = D ^ (2 * k + 1) * D * (-(B * D)) := by rw [hDB]
          _ = -((D ^ (2 * k + 1) * (D * B)) * D) := by noncomm_ring
          _ = -((D ^ (2 * k + 1) * (-(B * D))) * D) := by rw [hDB]
          _ = (D ^ (2 * k + 1) * B) * (D * D) := by noncomm_ring
          _ = (-(B * D ^ (2 * k + 1))) * (D * D) := by rw [ih]
          _ = -(B * (D ^ (2 * k + 1) * (D * D))) := by noncomm_ring
          _ = -(B * D ^ (2 * k + 1 + 2)) := by rw [← pow_two D, ← pow_add D (2 * k + 1) 2]
  have hB2 : B ^ 2 = 1 - D ^ 2 := eq_sub_of_add_eq' hsum
  have hstep : (2 : ℕ) • (D ^ (2 * m + 1) - D ^ (2 * m + 3)) =
      (D ^ (2 * m + 1) * B) * B - B * (D ^ (2 * m + 1) * B) := by
    have hpow3 : D ^ (2 * m + 3) = D ^ (2 * m + 1) * D ^ 2 := by
      rw [← pow_add]
    calc (2 : ℕ) • (D ^ (2 * m + 1) - D ^ (2 * m + 3))
        = (2 : ℕ) • (D ^ (2 * m + 1) * (1 - D ^ 2)) := by
            rw [hpow3, mul_sub, mul_one]
      _ = (2 : ℕ) • (D ^ (2 * m + 1) * B ^ 2) := by rw [hB2]
      _ = D ^ (2 * m + 1) * (B * B) + D ^ (2 * m + 1) * (B * B) := by
            rw [two_nsmul, sq]
      _ = (D ^ (2 * m + 1) * B) * B - (-(D ^ (2 * m + 1) * B)) * B := by
            noncomm_ring
      _ = (D ^ (2 * m + 1) * B) * B - B * (D ^ (2 * m + 1) * B) := by
            have hanti_m := hpow_anti m
            have hB_left : -(D ^ (2 * m + 1) * B) = B * D ^ (2 * m + 1) := by
              rw [hanti_m, neg_neg]
            rw [hB_left]
            noncomm_ring
  exact ⟨hanti, hsum, hstep⟩

/-- **Avron–Seiler–Simon Odd-Power Trace-Parity Invariance (E9):**
For any tracial additive functional `τ : A →+ ℂ` (`τ (x * y) = τ (y * x)`),
`τ ((P - Q) ^ (2 * m + 1)) = τ (P - Q)` for all `m : ℕ`. -/
theorem ass_odd_power_trace_invariant {A : Type*} [Ring A] {P Q : A}
    (hP : P * P = P) (hQ : Q * Q = Q)
    (τ : A →+ ℂ) (hτ : ∀ x y : A, τ (x * y) = τ (y * x)) (m : ℕ) :
    τ ((P - Q) ^ (2 * m + 1)) = τ (P - Q) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hcomm := (ass_commutator_step hP hQ m).2.2
      have hτ_comm : τ ((P - Q) ^ (2 * m + 1) * (P + Q - 1) * (P + Q - 1) -
          (P + Q - 1) * ((P - Q) ^ (2 * m + 1) * (P + Q - 1))) = 0 := by
        rw [map_sub, hτ _ (P + Q - 1), sub_self]
      have hτ_lhs := congrArg τ hcomm
      rw [map_nsmul, hτ_comm, nsmul_eq_mul, Nat.cast_ofNat] at hτ_lhs
      have hzero : τ ((P - Q) ^ (2 * m + 1) - (P - Q) ^ (2 * m + 3)) = 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        exact (mul_eq_zero.mp hτ_lhs).resolve_left h2
      rw [map_sub, sub_eq_zero] at hzero
      have hexp : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [hexp, ← hzero, ih]

/-- **Avron–Seiler–Simon `+1` Endpoint Kernel Characterization (E9):**
`(P - Q) x = x ↔ P x = x ∧ Q x = 0` for orthogonal projections `P, Q`. -/
theorem ass_endpoint_one_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {P Q : W →L[ℂ] W}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : W) :
    (P - Q) x = x ↔ P x = x ∧ Q x = 0 := by
  constructor
  · intro hx
    have hself_re : ∀ y : W, (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := fun y =>
      @inner_self_eq_norm_sq ℂ W _ _ _ y
    have hPQ_re : (⟪P x, x⟫_ℂ - ⟪Q x, x⟫_ℂ).re = ‖x‖ ^ 2 := by
      have h1 : ⟪(P - Q) x, x⟫_ℂ = ⟪x, x⟫_ℂ := congrArg (fun y => ⟪y, x⟫_ℂ) hx
      rw [sub_apply, inner_sub_left] at h1
      have hre := congrArg Complex.re h1
      rwa [hself_re x] at hre
    have hP_norm : (⟪P x, x⟫_ℂ).re = ‖P x‖ ^ 2 := by
      have hp : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
        calc ⟪P x, x⟫_ℂ = ⟪(P * P) x, x⟫_ℂ := by rw [hP.isIdempotentElem.eq]
          _ = ⟪P x, (star P) x⟫_ℂ := by
              change ⟪P (P x), x⟫_ℂ = _
              rw [← ContinuousLinearMap.adjoint_inner_right P (P x) x,
                ContinuousLinearMap.star_eq_adjoint]
          _ = ⟪P x, P x⟫_ℂ := by rw [hP.isSelfAdjoint]
      rw [hp]
      exact hself_re (P x)
    have hQ_norm : (⟪Q x, x⟫_ℂ).re = ‖Q x‖ ^ 2 := by
      have hq : ⟪Q x, x⟫_ℂ = ⟪Q x, Q x⟫_ℂ := by
        calc ⟪Q x, x⟫_ℂ = ⟪(Q * Q) x, x⟫_ℂ := by rw [hQ.isIdempotentElem.eq]
          _ = ⟪Q x, (star Q) x⟫_ℂ := by
              change ⟪Q (Q x), x⟫_ℂ = _
              rw [← ContinuousLinearMap.adjoint_inner_right Q (Q x) x,
                ContinuousLinearMap.star_eq_adjoint]
          _ = ⟪Q x, Q x⟫_ℂ := by rw [hQ.isSelfAdjoint]
      rw [hq]
      exact hself_re (Q x)
    have h1mP : ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
      have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
        calc ⟪P x, x - P x⟫_ℂ = ⟪x, (star P) (x - P x)⟫_ℂ := by
              rw [← ContinuousLinearMap.adjoint_inner_right P x (x - P x),
                ContinuousLinearMap.star_eq_adjoint]
          _ = ⟪x, P x - (P * P) x⟫_ℂ := by rw [hP.isSelfAdjoint, map_sub]; rfl
          _ = ⟪x, 0⟫_ℂ := by rw [hP.isIdempotentElem.eq, sub_self]
          _ = 0 := inner_zero_right _
      have hid := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (P x) (x - P x) horth
      simp only [← sq] at hid
      simpa [add_sub_cancel] using hid.symm
    rw [Complex.sub_re, hP_norm, hQ_norm] at hPQ_re
    have hQx0 : ‖Q x‖ = 0 := by
      have hsq : ‖Q x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖x - P x‖]
      exact (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    have hxPx0 : ‖x - P x‖ = 0 := by
      have hsq : ‖x - P x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖Q x‖]
      exact (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
    refine ⟨?_, norm_eq_zero.mp hQx0⟩
    exact (sub_eq_zero.mp (norm_eq_zero.mp hxPx0)).symm
  · rintro ⟨hPx, hQx⟩
    rw [sub_apply, hPx, hQx, sub_zero]

/-- **Avron–Seiler–Simon `-1` Endpoint Kernel Characterization (E9):**
`(P - Q) x = -x ↔ P x = 0 ∧ Q x = x` for orthogonal projections `P, Q`. -/
theorem ass_endpoint_neg_one_iff {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [CompleteSpace W] {P Q : W →L[ℂ] W}
    (hP : IsStarProjection P) (hQ : IsStarProjection Q) (x : W) :
    (P - Q) x = -x ↔ P x = 0 ∧ Q x = x := by
  have hswap := ass_endpoint_one_iff hQ hP x
  constructor
  · intro hx
    have hx' : (Q - P) x = x := by
      calc (Q - P) x = -((P - Q) x) := by simp
        _ = -(-x) := by rw [hx]
        _ = x := neg_neg x
    exact ⟨(hswap.mp hx').2, (hswap.mp hx').1⟩
  · rintro ⟨hPx, hQx⟩
    rw [sub_apply, hPx, hQx, zero_sub]

private lemma shaleVal_norm_le (n : ℕ) :
    ‖((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ)‖ ≤ (Real.sqrt 2)⁻¹ := by
  have h2le : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hsqrt : Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) + 2) := Real.sqrt_le_sqrt h2le
  have hs2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact inv_anti₀ hs2pos hsqrt

/-- **Shale `ℓ²` Hilbert–Schmidt Divergence Witness (E9):**
Diagonal operator `shaleDiagOp` on `ℓ²(ℕ)` with entries `1 / √(n + 2)`. -/
noncomputable def shaleDiagOp : L2Seq →L[ℂ] L2Seq :=
  diagL2Seq (fun n => ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ)) (Real.sqrt 2)⁻¹
    (by positivity) shaleVal_norm_le

theorem shaleDiagOp_norm_lt_one : ‖shaleDiagOp‖ < 1 := by
  have hle : ‖shaleDiagOp‖ ≤ (Real.sqrt 2)⁻¹ := diagL2Seq_norm_le _ _ _ _
  have h1lt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  exact hle.trans_lt (inv_lt_one_of_one_lt₀ h1lt)

private lemma shaleInvVal_norm_le (n : ℕ) :
    ‖((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ)‖ ≤ 2 := by
  have h2le : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
  have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  have hsub_ge : (1 / 2 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ := by linarith
  have hcast : ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) = (((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)),
    inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

theorem shaleDiagOp_one_sub_mul_star_isUnit :
    IsUnit (1 - shaleDiagOp * star shaleDiagOp) := by
  let invOp := diagL2Seq (fun n => ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ)) 2 (by norm_num)
    shaleInvVal_norm_le
  have hmul : ∀ n : ℕ, (1 - ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
      starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ)) *
      ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) = 1 := by
    intro n
    have hsq : (Real.sqrt ((n : ℝ) + 2))⁻¹ * (Real.sqrt ((n : ℝ) + 2))⁻¹ = ((n : ℝ) + 2)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
    have hne : (1 - ((n : ℝ) + 2)⁻¹ : ℂ) ≠ 0 := by
      have h2le : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith
      have hinv_le : ((n : ℝ) + 2)⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      exact_mod_cast (show (1 - ((n : ℝ) + 2)⁻¹ : ℝ) ≠ 0 by linarith)
    have hconj : starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) =
        ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) := by
      have hr : ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) = (((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hr, Complex.conj_ofReal]
    have hsqC : ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) * ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) =
        (((n : ℝ) + 2)⁻¹ : ℂ) := by
      exact_mod_cast hsq
    rw [hconj, hsqC]
    push_cast at hne ⊢
    exact mul_inv_cancel₀ hne
  have hstar : star shaleDiagOp =
      diagL2Seq (fun k => starRingEnd ℂ ((Real.sqrt ((k : ℝ) + 2))⁻¹ : ℂ))
        (Real.sqrt 2)⁻¹ (by positivity) (fun k => by simpa using shaleVal_norm_le k) :=
    diagL2Seq_star _ _ _ _
  have hshale_apply : ∀ (y : L2Seq) (k : ℕ),
      shaleDiagOp y k = ((Real.sqrt ((k : ℝ) + 2))⁻¹ : ℂ) * y k := fun _ _ => rfl
  have hinv_apply : ∀ (y : L2Seq) (k : ℕ),
      invOp y k = ((1 - ((k : ℝ) + 2)⁻¹)⁻¹ : ℂ) * y k := fun _ _ => rfl
  have hstar_apply : ∀ (y : L2Seq) (k : ℕ),
      (star shaleDiagOp) y k =
        starRingEnd ℂ ((Real.sqrt ((k : ℝ) + 2))⁻¹ : ℂ) * y k := by
    intro y k
    rw [hstar]
    rfl
  refine ⟨⟨1 - shaleDiagOp * star shaleDiagOp, invOp, ?_, ?_⟩, rfl⟩
  · ext x n
    change (invOp x) n - (shaleDiagOp ((star shaleDiagOp) (invOp x))) n = x n
    rw [hshale_apply, hstar_apply, hinv_apply]
    calc ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) * x n -
          ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
            (starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
              (((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) * x n))
        = (1 - ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
            starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ)) *
            ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) * x n := by ring
      _ = 1 * x n := by rw [hmul n]
      _ = x n := one_mul _
  · ext x n
    change (invOp (x - shaleDiagOp ((star shaleDiagOp) x))) n = x n
    rw [hinv_apply, lp.coeFn_sub, Pi.sub_apply, hshale_apply, hstar_apply]
    calc ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) *
          (x n - ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
            (starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) * x n))
        = (1 - ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) *
            starRingEnd ℂ ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ)) *
            ((1 - ((n : ℝ) + 2)⁻¹)⁻¹ : ℂ) * x n := by ring
      _ = 1 * x n := by rw [hmul n]
      _ = x n := one_mul _

theorem shaleDiagOp_not_hilbertSchmidt :
    ¬ Summable (fun n : ℕ => ‖shaleDiagOp (lp.single 2 n (1 : ℂ))‖ ^ 2) := by
  have heq : (fun n : ℕ => ‖shaleDiagOp (lp.single 2 n (1 : ℂ))‖ ^ 2) =
      fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) := by
    ext n
    have happly : shaleDiagOp (lp.single 2 n (1 : ℂ)) =
        ((Real.sqrt ((n : ℝ) + 2))⁻¹ : ℂ) • lp.single 2 n (1 : ℂ) := by
      ext k
      simp only [shaleDiagOp, diagL2Seq_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
        lp.single_apply]
      by_cases hk : k = n <;> simp [hk]
    rw [happly, norm_smul, l2Seq_single_norm, mul_one]
    simp only [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) + 2), one_div]
    push_cast
    rfl
  rw [heq, summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ)) 2]
  exact Real.not_summable_one_div_natCast

end AvronSeilerSimonAndShale

end InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic
