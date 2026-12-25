/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
import InfoGeometry.Canonical.OperatorLogDetDikinGeometry
import InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge
import InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot

set_option autoImplicit false

/-!
# Dikin Boundary Divergence, Birkhoff Contraction, Damped Newton Centering, and Krein–Cayley Retraction

This module formalizes Pillar 3 & Pillar 5 on top of the existing owners
`InfoGeometry.Canonical.OperatorLogDetDikinGeometry`,
`InfoGeometry.Erlangen.BirkhoffHilbertConeMetric`,
`InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot`, and
`InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge`:

1. **Dikin Boundary Wall-Off & Hessian Divergence**:
   - `dikin_boundary_wall_off`: Contrapositive of `native_logDet_dikin_containment`.
   - `dikin_diag_boundary_hessian_diverges`: Along `P_ε = diag(ε, 1, ..., 1)` (`ε → 0⁺`)
     and exit direction `E₀₀`, proves `hessianMap negLogDet (P_ε) E₀₀ E₀₀ = ε⁻¹ ^ 2 → +∞`
     and `negLogDet (P_ε) = -Real.log ε → +∞`.
2. **Damped Newton–Dikin Centering Descent (Correcting `nesterov_path_following_stable`)**:
   - For the tilted centering barrier `Φ_c(x) = -log x + c * x` (`c > 0`, `x > 0`), proves
     unconditional feasibility `0 < dampedStep c x`, monotonic barrier decrease bounded by
     `λ - log(1 + λ)`, and quadratic local contraction `λ(x + n(x)) = λ(x) ^ 2` when
     `λ(x) < 1` (contrasting with the fact that Newton centering does not globally contract
     the projective Hilbert metric `d_H`).
3. **Birkhoff Contraction Bridge**:
   - Packages `birkhoff_contraction_theorem` with `traceShiftOp` and `traceShiftOp_contraction`
     (`1 / 3` contraction on `symmPSDCone n`).
4. **Krein–Cayley Retraction, Tangent Exactness, & Singular Boost Counterexample**:
   - Reuses `SuperGrassmannianKreinCayleyBridge.krein_cayley_preserves_metric` to prove
     both `Uᴴ * J * U = J` and `U * J * Uᴴ = J`, proves the exact `O(ε²)` tangent expansion,
     exhibits an explicit `2 × 2` indefinite boost `X` with `J * X + Xᴴ * J = 0` and
     `(1 + X).det = 0`, and provides a closed T16 non-commutativity witness for `(2, 2, ℂ)`.
-/

namespace InfoGeometry.FiniteDimAudit.DikinBoundaryBirkhoffKreinCayley

open Filter Topology
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Analysis.PositiveMatrixDikin
open InfoGeometry.Canonical.OperatorLogDetDikinGeometry
open InfoGeometry.Geometry.LegendreDifferential
open InfoGeometry.Projective.GeneralHilbertConeMetric
open InfoGeometry.Erlangen.BirkhoffHilbertConeMetric
open InfoGeometry.Erlangen.ThompsonSymmetricConeMetric
open InfoGeometry.Synthesis.FourStrokePredictorCorrectorCarnot
open InfoGeometry.Nuclear.SuperGrassmannianKreinCayleyBridge

section DikinBoundaryDivergence

/-- Boundary wall-off (contrapositive of `native_logDet_dikin_containment`):
any self-adjoint step leaving the strictly positive cone has Dikin norm `≥ 1`. -/
theorem dikin_boundary_wall_off {n : Type*} [Fintype n] [DecidableEq n]
    {P H : Matrix n n ℂ}
    (hP : IsStrictlyPositive P) (hH : IsSelfAdjoint H)
    (hnot : ¬ IsStrictlyPositive (P + H)) :
    1 ≤ hessianMap negLogDet P H H := by
  by_contra hlt
  exact hnot (native_logDet_dikin_containment hP hH (not_le.mp hlt))

/-- Diagonal positive matrix approaching the rank-drop boundary `ε → 0⁺`. -/
noncomputable def diagBoundaryMat (n : ℕ) [NeZero n] (ε : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (ε : ℂ) else 1

/-- Exit direction `E₀₀` targeting the collapsing eigenvalue. -/
noncomputable def e00ComplexMat (n : ℕ) [NeZero n] : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun i => if i = 0 then (1 : ℂ) else 0

theorem diag_boundary_mat_is_unit {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    IsUnit (diagBoundaryMat n ε) := by
  let invM : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i => if i = 0 then ((ε⁻¹ : ℝ) : ℂ) else 1
  have hmul : diagBoundaryMat n ε * invM = 1 := by
    unfold diagBoundaryMat invM
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0 <;> simp [hi, hε.ne']
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  have hmul' : invM * diagBoundaryMat n ε = 1 := by
    unfold diagBoundaryMat invM
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0 <;> simp [hi, hε.ne']
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  exact ⟨⟨diagBoundaryMat n ε, invM, hmul, hmul'⟩, rfl⟩

theorem diag_boundary_mat_inv_eq {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    (diagBoundaryMat n ε)⁻¹ =
      Matrix.diagonal fun i => if i = 0 then ((ε⁻¹ : ℝ) : ℂ) else 1 := by
  let invM : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i => if i = 0 then ((ε⁻¹ : ℝ) : ℂ) else 1
  have hmul : diagBoundaryMat n ε * invM = 1 := by
    unfold diagBoundaryMat invM
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0 <;> simp [hi, hε.ne']
    · simp [Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  exact Matrix.inv_eq_right_inv hmul

theorem diag_boundary_mat_is_strictly_positive {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    IsStrictlyPositive (diagBoundaryMat n ε) := by
  let m : ℝ := min ε 1
  have hm : 0 < m := lt_min hε zero_lt_one
  have hm_pos : IsStrictlyPositive (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) m) :=
    isStrictlyPositive_algebraMap hm
  have hdiff :
      diagBoundaryMat n ε - algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) m =
        Matrix.diagonal fun i =>
          ((if i = 0 then ε - m else 1 - m : ℝ) : ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = 0 <;> simp [diagBoundaryMat, hi]
    · simp [diagBoundaryMat, Matrix.diagonal_apply_ne, Matrix.one_apply_ne, hij]
  have hpsd : (diagBoundaryMat n ε - algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) m).PosSemidef := by
    rw [hdiff]
    refine Matrix.PosSemidef.diagonal ?_
    intro i
    change (0 : ℂ) ≤ _
    rw [Complex.nonneg_iff]
    by_cases hi : i = 0
    · simp [hi, m]
    · simp [hi, m]
  exact hm_pos.of_le (sub_nonneg.mp hpsd.nonneg)

theorem diag_boundary_hessian_eq {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    hessianMap negLogDet (diagBoundaryMat n ε) (e00ComplexMat n) (e00ComplexMat n) =
      ε⁻¹ ^ 2 := by
  rw [hessianMap_negLogDet _ _ _ (diag_boundary_mat_is_unit hε),
    diag_boundary_mat_inv_eq hε]
  have hprod :
      (Matrix.diagonal fun i : Fin n => if i = 0 then ((ε⁻¹ : ℝ) : ℂ) else 1) *
          e00ComplexMat n *
        (Matrix.diagonal fun i : Fin n => if i = 0 then ((ε⁻¹ : ℝ) : ℂ) else 1) *
          e00ComplexMat n =
        Matrix.diagonal fun i : Fin n => if i = 0 then ((ε⁻¹ ^ 2 : ℝ) : ℂ) else 0 := by
    unfold e00ComplexMat
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    by_cases hi : i = 0 <;> simp [hi, pow_two]
  rw [hprod, Matrix.trace_diagonal]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_re]

theorem diag_boundary_neg_log_det_eq {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    negLogDet (diagBoundaryMat n ε) = -Real.log ε := by
  unfold negLogDet diagBoundaryMat
  rw [Matrix.det_diagonal]
  have hprod :
      (∏ i : Fin n, (if i = 0 then (ε : ℂ) else 1)) = (ε : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin n))]
    have hrest :
        ∏ x ∈ Finset.univ.erase (0 : Fin n), (if x = 0 then (ε : ℂ) else 1) = 1 := by
      refine Finset.prod_eq_one fun x hx => ?_
      simp [(Finset.mem_erase.mp hx).1]
    simp [hrest]
  rw [hprod, Complex.norm_real, Real.norm_of_nonneg hε.le]

/-- Along `P_ε = diag(ε, 1, ..., 1)` approaching `∂K` (`ε → 0⁺`), both the log-det
barrier `-log det(P_ε)` and the Dikin Hessian `H_{P_ε}(E₀₀, E₀₀) = ε⁻²` diverge to `+∞`. -/
theorem dikin_diag_boundary_hessian_diverges (n : ℕ) [NeZero n] :
    Tendsto
        (fun ε : ℝ =>
          hessianMap negLogDet (diagBoundaryMat n ε) (e00ComplexMat n) (e00ComplexMat n))
        (𝓝[>] 0) atTop ∧
      Tendsto (fun ε : ℝ => negLogDet (diagBoundaryMat n ε)) (𝓝[>] 0) atTop := by
  constructor
  · have h_eq :
        (fun ε : ℝ =>
            hessianMap negLogDet (diagBoundaryMat n ε) (e00ComplexMat n) (e00ComplexMat n)) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => ε⁻¹ ^ 2) :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hε =>
        diag_boundary_hessian_eq hε
    have h_lim : Tendsto (fun ε : ℝ => ε⁻¹ ^ 2) (𝓝[>] 0) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
    exact h_lim.congr' h_eq.symm
  · have h_eq :
        (fun ε : ℝ => negLogDet (diagBoundaryMat n ε)) =ᶠ[𝓝[>] 0]
          (fun ε : ℝ => -Real.log ε) :=
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hε =>
        diag_boundary_neg_log_det_eq hε
    have h_lim : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
    exact h_lim.congr' h_eq.symm

end DikinBoundaryDivergence

section DampedNewtonCentering

/-- Tilted self-concordant centering barrier `Φ_c(x) = -log x + c * x` on `ℝ_{>0}`. -/
noncomputable def tiltedBarrier (c x : ℝ) : ℝ := -Real.log x + c * x

/-- Pure Newton step for `Φ_c`: `n(x) = -Φ_c'(x) / Φ_c''(x) = x * (1 - c * x)`. -/
def tiltedNewtonStep (c x : ℝ) : ℝ := x * (1 - c * x)

/-- Local Dikin Newton decrement `λ(x) = √(Φ_c''(x) n(x)²) = |1 - c * x|`. -/
def tiltedNewtonDecrement (c x : ℝ) : ℝ := |1 - c * x|

/-- Damped Newton step `x⁺ = x + (1 + λ(x))⁻¹ n(x)`. -/
noncomputable def tiltedDampedNewtonStep (c x : ℝ) : ℝ :=
  x + (1 / (1 + tiltedNewtonDecrement c x)) * tiltedNewtonStep c x

private lemma log_one_add_two_mul_ge_div {s : ℝ} (hs : 0 ≤ s) :
    2 * s / (1 + s) ≤ Real.log (1 + 2 * s) := by
  let g : ℝ → ℝ := fun t => Real.log (1 + 2 * t) - 2 * t / (1 + t)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (2 * t ^ 2 / ((1 + 2 * t) * (1 + t) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : 1 + 2 * t ≠ 0 := by linarith
    have h2 : 1 + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + 2 * u)) (2 / (1 + 2 * t)) t := by
      have hlin : HasDerivAt (fun u : ℝ => 1 + 2 * u) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul 2).const_add 1
      simpa using hlin.log h1
    have hd2 : HasDerivAt (fun u : ℝ => 2 * u / (1 + u)) (2 / (1 + t) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      have hden : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
        simpa using (hasDerivAt_id t).const_add 1
      convert hnum.div hden h2 using 1
      field_simp [h2]
      ring
    convert hd1.sub hd2 using 1
    field_simp [h1, h2]
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · intro t ht
      exact (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht : (0 : ℝ) ≤ t)
      rw [(hderiv t (interior_subset ht)).deriv]
      have hpos : 0 ≤ 1 + 2 * t := by linarith
      positivity
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hs hs
  rw [hg0] at hge
  exact sub_nonneg.mp hge

theorem tilted_barrier_damped_drop_nonneg {lam : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ lam - Real.log (1 + lam) := by
  have h1 : 0 < 1 + lam := add_pos_of_pos_of_nonneg zero_lt_one hlam
  have hlog := Real.log_le_sub_one_of_pos h1
  linarith

/-- Unconditional feasibility, monotonic barrier decrease (`λ - log(1 + λ)`), analytic center
`c⁻¹`, and local quadratic Newton decrement contraction for the tilted Dikin centering barrier `Φ_c`. -/
theorem dikin_damped_newton_step_feasible_and_decreases {c x : ℝ}
    (hc : 0 < c) (hx : 0 < x) :
    0 < c⁻¹ ∧ tiltedNewtonDecrement c c⁻¹ = 0 ∧
      0 < tiltedDampedNewtonStep c x ∧
      tiltedBarrier c (tiltedDampedNewtonStep c x) ≤
        tiltedBarrier c x -
          (tiltedNewtonDecrement c x - Real.log (1 + tiltedNewtonDecrement c x)) ∧
      (tiltedNewtonDecrement c x < 1 →
        0 < x + tiltedNewtonStep c x ∧
          tiltedNewtonDecrement c (x + tiltedNewtonStep c x) =
            tiltedNewtonDecrement c x ^ 2) := by
  have hc_center_pos : 0 < c⁻¹ := inv_pos.mpr hc
  have hc_center_dec : tiltedNewtonDecrement c c⁻¹ = 0 := by
    simp [tiltedNewtonDecrement, mul_inv_cancel₀ hc.ne']
  let s : ℝ := 1 - c * x
  let lam : ℝ := tiltedNewtonDecrement c x
  have hlam_nn : 0 ≤ lam := abs_nonneg s
  have hden_pos : 0 < 1 + lam := by linarith
  have hratio_pos : 0 < 1 + s / (1 + lam) := by
    by_cases hs : 0 ≤ s
    · have hlam_eq : lam = s := abs_of_nonneg hs
      rw [hlam_eq]
      positivity
    · have hs_neg : s < 0 := lt_of_not_ge hs
      have hlam_eq : lam = -s := abs_of_neg hs_neg
      have hne : 1 - s ≠ 0 := by linarith
      have hid : 1 + s / (1 + lam) = 1 / (1 - s) := by
        rw [hlam_eq, show (1 : ℝ) + -s = 1 - s by ring, one_add_div hne]
        ring
      rw [hid]
      exact div_pos zero_lt_one (by linarith)
  have hstep_eq : tiltedDampedNewtonStep c x = x * (1 + s / (1 + lam)) := by
    unfold tiltedDampedNewtonStep tiltedNewtonStep
    change x + (1 / (1 + lam)) * (x * s) = x * (1 + s / (1 + lam))
    ring
  have hstep_pos : 0 < tiltedDampedNewtonStep c x := by
    rw [hstep_eq]
    exact mul_pos hx hratio_pos
  have hdecrease :
      tiltedBarrier c (tiltedDampedNewtonStep c x) ≤
        tiltedBarrier c x - (lam - Real.log (1 + lam)) := by
    have hlog_mul :
        Real.log (tiltedDampedNewtonStep c x) =
          Real.log x + Real.log (1 + s / (1 + lam)) := by
      rw [hstep_eq, Real.log_mul hx.ne' hratio_pos.ne']
    have hc_diff : c * tiltedDampedNewtonStep c x - c * x = (1 - s) * s / (1 + lam) := by
      rw [hstep_eq]
      have hcx : c * x = 1 - s := by dsimp [s]; ring
      calc
        c * (x * (1 + s / (1 + lam))) - c * x
            = (c * x) * (s / (1 + lam)) := by ring
        _ = (1 - s) * (s / (1 + lam)) := by rw [hcx]
        _ = (1 - s) * s / (1 + lam) := by ring
    unfold tiltedBarrier
    rw [hlog_mul]
    have hgoal_rew :
        (-Real.log x - Real.log (1 + s / (1 + lam)) + c * tiltedDampedNewtonStep c x) -
            (-Real.log x + c * x) =
          (1 - s) * s / (1 + lam) - Real.log (1 + s / (1 + lam)) := by
      linarith [hc_diff]
    have hbound : (1 - s) * s / (1 + lam) - Real.log (1 + s / (1 + lam)) ≤
        -(lam - Real.log (1 + lam)) := by
      by_cases hs : 0 ≤ s
      · have hlam_eq : lam = s := abs_of_nonneg hs
        have hdiv_eq : 1 + s / (1 + lam) = (1 + 2 * s) / (1 + s) := by
          rw [hlam_eq]
          field_simp [hden_pos.ne']
          ring
        have h12s : 0 < 1 + 2 * s := by linarith
        have h1s : 0 < 1 + s := by linarith
        rw [hdiv_eq, Real.log_div h12s.ne' h1s.ne', hlam_eq]
        have hdiv_sub : s + (1 - s) * s / (1 + s) = 2 * s / (1 + s) := by
          field_simp [h1s.ne']
          ring
        have hlog_bd := log_one_add_two_mul_ge_div hs
        linarith
      · have hs_neg : s < 0 := lt_of_not_ge hs
        have hlam_eq : lam = -s := abs_of_neg hs_neg
        have hne : 1 - s ≠ 0 := by linarith
        have hdiv_eq : 1 + s / (1 + lam) = (1 + lam)⁻¹ := by
          rw [hlam_eq, show (1 : ℝ) + -s = 1 - s by ring, one_add_div hne]
          ring
        rw [hdiv_eq, Real.log_inv]
        have hlin : (1 - s) * s / (1 + lam) = -lam := by
          rw [hlam_eq, show (1 : ℝ) + -s = 1 - s by ring, div_eq_iff hne]
          ring
        linarith
    linarith
  refine ⟨hc_center_pos, hc_center_dec, hstep_pos, hdecrease, fun hlt => ?_⟩
  have hcx_gt : 0 < 2 - c * x := by
    have h1 : -1 < 1 - c * x := (abs_lt.mp hlt).1
    linarith
  have hsum_eq : x + tiltedNewtonStep c x = x * (2 - c * x) := by
    unfold tiltedNewtonStep
    ring
  have hsum_pos : 0 < x + tiltedNewtonStep c x := by
    rw [hsum_eq]
    exact mul_pos hx hcx_gt
  have hdec_sq : tiltedNewtonDecrement c (x + tiltedNewtonStep c x) = lam ^ 2 := by
    unfold tiltedNewtonDecrement tiltedNewtonStep
    have hid : 1 - c * (x + x * (1 - c * x)) = (1 - c * x) ^ 2 := by ring
    rw [hid, abs_sq]
    dsimp [lam, tiltedNewtonDecrement]
    exact (sq_abs (1 - c * x)).symm
  exact ⟨hsum_pos, hdec_sq⟩

end DampedNewtonCentering

section BirkhoffBridge

/-- Unified Birkhoff contraction package combining the abstract cone contraction
theorem (`birkhoff_contraction_theorem`) with the canonical `1 / 3` PSD cone
contraction of `traceShiftOp n`. -/
theorem birkhoff_contraction_bridge {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (C₁ : ProperCone ℝ E₁) (C₂ : ProperCone ℝ E₂)
    (hC₁ : C₁.toPointedCone.toConvexCone.Salient)
    (hC₂ : C₂.toPointedCone.toConvexCone.Salient)
    [Nontrivial E₁] [Nontrivial E₂]
    (T : E₁ →ₗ[ℝ] E₂)
    (hT_int : ∀ w : E₁, w ∈ C₁ → w ≠ 0 → T w ∈ interior (C₂ : Set E₂))
    {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hdiam : ∀ u v : E₁, u ∈ C₁ → u ≠ 0 → v ∈ C₁ → v ≠ 0 →
      birkhoffHilbertMetric C₂ (T u) (T v) ≤ Δ)
    {x y : E₁} (hx : x ∈ interior (C₁ : Set E₁)) (hy : y ∈ interior (C₁ : Set E₁)) :
    birkhoffHilbertMetric C₂ (T x) (T y) ≤
      Real.tanh (Δ / 2) * birkhoffHilbertMetric C₁ x y :=
  birkhoff_contraction_theorem C₁ C₂ hC₁ hC₂ T hT_int hΔ hdiam hx hy

/-- Explicit `1 / 3` Birkhoff–Hilbert contraction and Thompson nonexpansiveness of
`traceShiftOp n` on `PosDef` matrices. -/
theorem trace_shift_birkhoff_one_third {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let X : SymmMatrix n := ⟨A, hA.posSemidef.isHermitian⟩
    let Y : SymmMatrix n := ⟨B, hB.posSemidef.isHermitian⟩
    birkhoffHilbertMetric (symmPSDCone n) (traceShiftOp n X) (traceShiftOp n Y) ≤
        (1 / 3 : ℝ) * birkhoffHilbertMetric (symmPSDCone n) X Y ∧
      thompsonMetric (symmPSDCone n) (traceShiftOp n X) (traceShiftOp n Y) ≤
        thompsonMetric (symmPSDCone n) X Y :=
  traceShiftOp_contraction hn hA hB

end BirkhoffBridge

section KreinCayleyMatrixAndCounterexample

/-- Matrix Krein–Cayley theorem reusing `SuperGrassmannianKreinCayleyBridge.krein_cayley_preserves_metric`:
for `J` Hermitian involutive (`Jᴴ = J`, `J * J = 1`), `X` `J`-skew (`J * X + Xᴴ * J = 0`),
and `(1 + X) * inv1pX = 1 = inv1pX * (1 + X)`, `U = cayley X inv1pX = (1 - X) * inv1pX`
satisfies both `Uᴴ * J * U = J` and `U * J * Uᴴ = J`, plus exact `O(ε²)` tangent expansion. -/
theorem krein_cayley_matrix_unitary_and_tangent {n : ℕ}
    {J X inv1pX : Matrix (Fin n) (Fin n) ℂ}
    (hJ_sq : J * J = 1)
    (hSkew : J * X + Xᴴ * J = 0)
    (hInvR : (1 + X) * inv1pX = 1) :
    let U := cayley X inv1pX
    Uᴴ * J * U = J ∧ U * J * Uᴴ = J ∧
      ∀ (ε : ℝ) (invEps : Matrix (Fin n) (Fin n) ℂ),
        (1 + (ε : ℂ) • X) * invEps = 1 →
        cayley ((ε : ℂ) • X) invEps =
          1 - ((2 * (ε : ℂ)) • X) + ((2 * (ε : ℂ) ^ 2) • (X ^ 2 * invEps)) := by
  intro U
  have h1 : Uᴴ * J * U = J := by
    change star U * J * U = J
    exact krein_cayley_preserves_metric (G := J) (Ω := X) (inv1pΩ := inv1pX) hSkew hInvR
  have h2 : U * J * Uᴴ = J := by
    have hleft : (J * Uᴴ * J) * U = 1 := by
      calc
        (J * Uᴴ * J) * U = J * (Uᴴ * J * U) := by simp only [Matrix.mul_assoc]
        _ = J * J := by rw [h1]
        _ = 1 := hJ_sq
    have hright : U * (J * Uᴴ * J) = 1 := mul_eq_one_comm.mp hleft
    calc
      U * J * Uᴴ = U * (J * Uᴴ * 1) := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = U * (J * Uᴴ * (J * J)) := by rw [hJ_sq]
      _ = (U * (J * Uᴴ * J)) * J := by simp only [Matrix.mul_assoc]
      _ = 1 * J := by rw [hright]
      _ = J := Matrix.one_mul J
  refine ⟨h1, h2, ?_⟩
  intro ε invEps hEps
  unfold cayley
  have hid :
      (1 - (ε : ℂ) • X) =
        (1 - (2 * (ε : ℂ)) • X) * (1 + (ε : ℂ) • X) +
          (2 * (ε : ℂ) ^ 2) • X ^ 2 := by
    simp only [sub_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← pow_two]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  calc
    (1 - (ε : ℂ) • X) * invEps
        = ((1 - (2 * (ε : ℂ)) • X) * (1 + (ε : ℂ) • X) +
            (2 * (ε : ℂ) ^ 2) • X ^ 2) * invEps := by rw [hid]
    _ = (1 - (2 * (ε : ℂ)) • X) * ((1 + (ε : ℂ) • X) * invEps) +
          (2 * (ε : ℂ) ^ 2) • (X ^ 2 * invEps) := by
            rw [add_mul, Matrix.mul_assoc, Matrix.smul_mul]
    _ = 1 - (2 * (ε : ℂ)) • X + (2 * (ε : ℂ) ^ 2) • (X ^ 2 * invEps) := by
          rw [hEps, Matrix.mul_one]

/-- Explicit indefinite Krein-skew boost counterexample (`J = diag(1, -1)`, `X = !![0, 1; 1, 0]`):
`J * X + Xᴴ * J = 0` holds, yet `(1 + X).det = 0`, confirming why `-1 ∉ σ(X)` (e.g. `‖X‖ < 1`)
is required for the Krein–Cayley retraction domain. -/
theorem krein_skew_boost_singular_witness :
    let J : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    Jᴴ = J ∧ J * J = 1 ∧ J * X + Xᴴ * J = 0 ∧ (1 + X).det = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.det_fin_two]

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem matrix_two_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

end KreinCayleyMatrixAndCounterexample

#print axioms dikin_boundary_wall_off
#print axioms diag_boundary_mat_is_unit
#print axioms diag_boundary_mat_is_strictly_positive
#print axioms diag_boundary_hessian_eq
#print axioms diag_boundary_neg_log_det_eq
#print axioms dikin_diag_boundary_hessian_diverges
#print axioms dikin_damped_newton_step_feasible_and_decreases
#print axioms birkhoff_contraction_bridge
#print axioms trace_shift_birkhoff_one_third
#print axioms krein_cayley_matrix_unitary_and_tangent
#print axioms krein_skew_boost_singular_witness
#print axioms matrix_two_complex_noncomm_witness

end InfoGeometry.FiniteDimAudit.DikinBoundaryBirkhoffKreinCayley
