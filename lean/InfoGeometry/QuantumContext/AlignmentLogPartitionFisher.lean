/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Log-Partition Derivatives, Fisher Covariance, and Gibbs Variational Optimality

This module formalizes Priority 3 of the Grammar–GNS–Cartan–Hopf dossier:

* **Log-partition first directional derivative**:
  `∂_v ψ(s) = E_{p_s}[v]` where `ψ(s) = log ∑_d b_d exp(s_d)` and
  `p_s(d) = b_d exp(s_d) / Z(s)`.
* **Log-partition second directional derivative (Fisher covariance)**:
  `∂_w (E_{p_s}[v]) = Cov_{p_s}(v, w) = E_{p_s}[v w] - E_{p_s}[v] E_{p_s}[w]`.
* **Variance identity and positive semidefiniteness**:
  `Cov_p(v, v) = E_p[(v - E_p[v])^2] ≥ 0`.
* **Gibbs variational principle**:
  `E_q[s] - D_KL(q ‖ b) ≤ ψ(s)` for every strictly positive distribution `q`
  with equality at the tilted Gibbs distribution `q = gibbsProb b s`.
-/

namespace InfoGeometry.QuantumContext.AlignmentLogPartitionFisher

section ExponentialFamily

variable {D : Type*} [Fintype D]

/-- Partition function `Z(s) = ∑ d, b d * exp (s d)`. -/
noncomputable def partitionZ (b s : D → ℝ) : ℝ := ∑ d, b d * Real.exp (s d)

/-- Log-partition function `ψ(s) = log Z(s)`. -/
noncomputable def logPartition (b s : D → ℝ) : ℝ := Real.log (partitionZ b s)

/-- Gibbs tilted distribution `p_s(d) = b d * exp (s d) / Z(s)`. -/
noncomputable def gibbsProb (b s : D → ℝ) (d : D) : ℝ :=
  b d * Real.exp (s d) / partitionZ b s

/-- Expectation `E_p[f] = ∑ d, p d * f d`. -/
noncomputable def expect (p f : D → ℝ) : ℝ := ∑ d, p d * f d

/-- Covariance `Cov_p(f, g) = E_p[f * g] - E_p[f] * E_p[g]`. -/
noncomputable def cov (p f g : D → ℝ) : ℝ :=
  expect p (fun d => f d * g d) - expect p f * expect p g

/-- KL divergence relative to a positive weight vector `b`: `∑ d, q d * log (q d / b d)`. -/
noncomputable def klDiv (q p : D → ℝ) : ℝ := ∑ d, q d * Real.log (q d / p d)

theorem partitionZ_pos [Nonempty D] {b : D → ℝ} (hb : ∀ d, 0 < b d) (s : D → ℝ) :
    0 < partitionZ b s :=
  Finset.sum_pos (fun d _ => mul_pos (hb d) (Real.exp_pos (s d))) Finset.univ_nonempty

/-- A nonnegative base vector with positive total mass has a positive
partition function after every finite real score tilt. Zero-weight alternatives
remain in the index type and retain zero Gibbs mass. -/
theorem partitionZ_pos_of_nonneg_total [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s : D → ℝ) :
    0 < partitionZ b s := by
  apply Finset.sum_pos'
  · intro d _
    exact mul_nonneg (hb d) (Real.exp_pos (s d)).le
  · obtain ⟨d, hd, hbd⟩ :=
      (Finset.sum_pos_iff_of_nonneg (f := b) (s := Finset.univ)
        (fun d _ => hb d)).mp hbase
    exact ⟨d, hd, mul_pos hbd (Real.exp_pos (s d))⟩

theorem gibbsProb_pos [Nonempty D] {b : D → ℝ} (hb : ∀ d, 0 < b d) (s : D → ℝ) (d : D) :
    0 < gibbsProb b s d :=
  div_pos (mul_pos (hb d) (Real.exp_pos (s d))) (partitionZ_pos hb s)

/-- Gibbs probabilities are nonnegative for a nonnegative base vector with
positive total mass. -/
theorem gibbsProb_nonneg_of_nonneg_total [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s : D → ℝ) (d : D) :
    0 ≤ gibbsProb b s d := by
  exact div_nonneg (mul_nonneg (hb d) (Real.exp_pos (s d)).le)
    (partitionZ_pos_of_nonneg_total hb hbase s).le

/-- Finite Gibbs tilting preserves the support of a nonnegative base vector. -/
theorem gibbsProb_eq_zero_iff_base_eq_zero [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s : D → ℝ) (d : D) :
    gibbsProb b s d = 0 ↔ b d = 0 := by
  simp [gibbsProb, (partitionZ_pos_of_nonneg_total hb hbase s).ne']

theorem sum_gibbsProb [Nonempty D] {b : D → ℝ} (hb : ∀ d, 0 < b d) (s : D → ℝ) :
    ∑ d, gibbsProb b s d = 1 := by
  dsimp [gibbsProb]
  rw [← Finset.sum_div]
  exact div_self (partitionZ_pos hb s).ne'

/-- The Gibbs tilt of any nonnegative positive-mass base vector is normalized. -/
theorem sum_gibbsProb_of_nonneg_total [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s : D → ℝ) :
    ∑ d, gibbsProb b s d = 1 := by
  dsimp [gibbsProb]
  rw [← Finset.sum_div]
  exact div_self (partitionZ_pos_of_nonneg_total hb hbase s).ne'

private theorem hasDerivAt_linear (a v : ℝ) :
    HasDerivAt (fun t : ℝ => a + t * v) v 0 := by
  have h : HasDerivAt (fun t : ℝ => a + t * v) (0 + 1 * v) 0 :=
    (hasDerivAt_const 0 a).add ((hasDerivAt_id 0).mul_const v)
  simpa using h

private theorem hasDerivAt_gibbsTerm (b s v : ℝ) :
    HasDerivAt (fun t : ℝ => b * Real.exp (s + t * v)) (b * Real.exp s * v) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.exp (s + t * v))
      (Real.exp (s + 0 * v) * v) 0 :=
    (hasDerivAt_linear s v).exp
  have h2 := h1.const_mul b
  simpa [mul_assoc] using h2

private theorem hasDerivAt_partitionZ (b s v : D → ℝ) :
    HasDerivAt (fun t : ℝ => partitionZ b (fun d => s d + t * v d))
      (∑ d, b d * Real.exp (s d) * v d) 0 := by
  dsimp [partitionZ]
  exact HasDerivAt.fun_sum fun d _ => hasDerivAt_gibbsTerm (b d) (s d) (v d)

/-- First directional derivative of log-partition equals expectation:
`d/dt|_{t=0} ψ(s + t v) = E_{p_s}[v]`. -/
theorem hasDerivAt_logPartition_of_nonneg_total [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s v : D → ℝ) :
    HasDerivAt (fun t : ℝ => logPartition b (fun d => s d + t * v d))
      (expect (gibbsProb b s) v) 0 := by
  have hZ0 : partitionZ b s ≠ 0 :=
    (partitionZ_pos_of_nonneg_total hb hbase s).ne'
  have hZ0' : partitionZ b (fun d => s d + 0 * v d) ≠ 0 := by
    simpa using hZ0
  have hlog := (hasDerivAt_partitionZ b s v).log hZ0'
  refine hlog.congr_deriv ?_
  simp only [zero_mul, add_zero]
  dsimp [expect, gibbsProb]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [div_mul_eq_mul_div]

/-- Full-support form of the first log-partition derivative, retained as a
compatibility wrapper over the positive-total theorem. -/
theorem hasDerivAt_logPartition [Nonempty D] {b : D → ℝ} (hb : ∀ d, 0 < b d)
    (s v : D → ℝ) :
    HasDerivAt (fun t : ℝ => logPartition b (fun d => s d + t * v d))
      (expect (gibbsProb b s) v) 0 := by
  have hnonneg : ∀ d, 0 ≤ b d := fun d => (hb d).le
  have hbase : 0 < ∑ d, b d := Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty
  exact hasDerivAt_logPartition_of_nonneg_total hnonneg hbase s v

/-- Second directional derivative of log-partition equals Fisher covariance:
`d/dt|_{t=0} E_{p_{s + t w}}[v] = Cov_{p_s}(v, w)`. -/
theorem hasDerivAt_expect_gibbsProb_of_nonneg_total [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 ≤ b d) (hbase : 0 < ∑ d, b d) (s v w : D → ℝ) :
    HasDerivAt (fun t : ℝ => expect (gibbsProb b (fun d => s d + t * w d)) v)
      (cov (gibbsProb b s) v w) 0 := by
  have hnum_eq : (fun t : ℝ => expect (gibbsProb b (fun d => s d + t * w d)) v) =
      fun t : ℝ => (∑ d, b d * Real.exp (s d + t * w d) * v d) /
        partitionZ b (fun d => s d + t * w d) := by
    ext t
    dsimp [expect, gibbsProb]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hnum_eq]
  have hN : HasDerivAt (fun t : ℝ => ∑ d, b d * Real.exp (s d + t * w d) * v d)
      (∑ d, (b d * Real.exp (s d) * w d) * v d) 0 :=
    HasDerivAt.fun_sum fun d _ =>
      (hasDerivAt_gibbsTerm (b d) (s d) (w d)).mul_const (v d)
  have hZ := hasDerivAt_partitionZ b s w
  have hZ0 : partitionZ b (fun d => s d + 0 * w d) ≠ 0 := by
    simpa using (partitionZ_pos_of_nonneg_total hb hbase s).ne'
  have hdiv := hN.div hZ hZ0
  refine hdiv.congr_deriv ?_
  have hZ_ne : partitionZ b s ≠ 0 :=
    (partitionZ_pos_of_nonneg_total hb hbase s).ne'
  simp only [zero_mul, add_zero]
  dsimp [cov, expect, gibbsProb]
  have hA : (∑ d, b d * Real.exp (s d) * w d * v d) / partitionZ b s =
      ∑ d, (b d * Real.exp (s d) / partitionZ b s) * (v d * w d) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hB : (∑ d, b d * Real.exp (s d) * v d) / partitionZ b s =
      ∑ d, (b d * Real.exp (s d) / partitionZ b s) * v d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hC : (∑ d, b d * Real.exp (s d) * w d) / partitionZ b s =
      ∑ d, (b d * Real.exp (s d) / partitionZ b s) * w d := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [← hA, ← hB, ← hC]
  field_simp [hZ_ne]

/-- Full-support compatibility theorem for the derivative of Gibbs
expectations. -/
theorem hasDerivAt_expect_gibbsProb [Nonempty D] {b : D → ℝ}
    (hb : ∀ d, 0 < b d) (s v w : D → ℝ) :
    HasDerivAt (fun t : ℝ => expect (gibbsProb b (fun d => s d + t * w d)) v)
      (cov (gibbsProb b s) v w) 0 := by
  have hnonneg : ∀ d, 0 ≤ b d := fun d => (hb d).le
  have hbase : 0 < ∑ d, b d := Finset.sum_pos (fun d _ => hb d) Finset.univ_nonempty
  exact hasDerivAt_expect_gibbsProb_of_nonneg_total hnonneg hbase s v w

/-- Variance identity: `Cov_p(v, v) = ∑ d, p d * (v d - E_p[v])^2` when `∑ d, p d = 1`. -/
theorem cov_self_eq_expect_sq_sub {p v : D → ℝ} (hp : ∑ d, p d = 1) :
    cov p v v = ∑ d, p d * (v d - expect p v) ^ 2 := by
  dsimp [cov, expect]
  set m : ℝ := ∑ d, p d * v d
  have hexp : ∀ d, p d * (v d - m) ^ 2 = p d * (v d * v d) - 2 * m * (p d * v d) + m ^ 2 * p d := by
    intro d; ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hp]
  change (∑ d, p d * (v d * v d)) - m * m = (∑ d, p d * (v d * v d)) - 2 * m * m + m ^ 2 * 1
  ring

/-- Positive semidefiniteness of the Fisher variance: `0 ≤ Cov_p(v, v)`. -/
theorem cov_self_nonneg {p v : D → ℝ} (hp_nonneg : ∀ d, 0 ≤ p d) (hp : ∑ d, p d = 1) :
    0 ≤ cov p v v := by
  rw [cov_self_eq_expect_sq_sub hp]
  exact Finset.sum_nonneg fun d _ => mul_nonneg (hp_nonneg d) (sq_nonneg _)

/-- Gibbs variational inequality: `E_q[s] - D_KL(q ‖ b) ≤ ψ(s)` for every
positive probability vector `q`. -/
theorem gibbs_variational_le [Nonempty D] {b q : D → ℝ}
    (hb : ∀ d, 0 < b d) (hq_pos : ∀ d, 0 < q d) (hq_sum : ∑ d, q d = 1)
    (s : D → ℝ) :
    expect q s - klDiv q b ≤ logPartition b s := by
  have hZpos : 0 < partitionZ b s := partitionZ_pos hb s
  have hbound : ∑ d, q d * Real.log (gibbsProb b s d / q d) ≤ 0 := by
    have hpt : ∀ d, q d * Real.log (gibbsProb b s d / q d) ≤ gibbsProb b s d - q d := by
      intro d
      have hp : 0 < gibbsProb b s d := gibbsProb_pos hb s d
      have hlog := Real.log_le_sub_one_of_pos (div_pos hp (hq_pos d))
      have hmul := mul_le_mul_of_nonneg_left hlog (hq_pos d).le
      have hrhs : q d * (gibbsProb b s d / q d - 1) = gibbsProb b s d - q d := by
        field_simp [(hq_pos d).ne']
      exact hmul.trans_eq hrhs
    have hsum := Finset.sum_le_sum fun d (_ : d ∈ Finset.univ) => hpt d
    rw [Finset.sum_sub_distrib, sum_gibbsProb hb s, hq_sum, sub_self] at hsum
    exact hsum
  have hid : ∑ d, q d * Real.log (gibbsProb b s d / q d) =
      expect q s - klDiv q b - logPartition b s := by
    have hpt : ∀ d, q d * Real.log (gibbsProb b s d / q d) =
        q d * s d - q d * Real.log (q d / b d) - q d * logPartition b s := by
      intro d
      dsimp [gibbsProb, logPartition]
      have hbd : b d ≠ 0 := (hb d).ne'
      have hqd : q d ≠ 0 := (hq_pos d).ne'
      have hexp : Real.exp (s d) ≠ 0 := (Real.exp_pos (s d)).ne'
      have hlog1 : Real.log (b d * Real.exp (s d) / partitionZ b s / q d) =
          Real.log (Real.exp (s d) * (b d / q d) / partitionZ b s) := by
        congr 1; field_simp [hbd, hqd, hZpos.ne']
      rw [hlog1, Real.log_div (mul_ne_zero hexp (div_ne_zero hbd hqd)) hZpos.ne',
        Real.log_mul hexp (div_ne_zero hbd hqd), Real.log_exp]
      have hinv : Real.log (b d / q d) = -Real.log (q d / b d) := by
        rw [← inv_div, Real.log_inv]
      rw [hinv]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
    rfl
  rw [hid] at hbound
  linarith

/-- Gibbs variational equality: `E_{p_s}[s] - D_KL(p_s ‖ b) = ψ(s)`. -/
theorem gibbs_variational_eq_tilted [Nonempty D] {b : D → ℝ} (hb : ∀ d, 0 < b d)
    (s : D → ℝ) :
    expect (gibbsProb b s) s - klDiv (gibbsProb b s) b = logPartition b s := by
  dsimp [expect, klDiv, gibbsProb, logPartition]
  have hZpos : 0 < partitionZ b s := partitionZ_pos hb s
  have hpt : ∀ d, (b d * Real.exp (s d) / partitionZ b s) * s d -
      (b d * Real.exp (s d) / partitionZ b s) *
        Real.log ((b d * Real.exp (s d) / partitionZ b s) / b d) =
      (b d * Real.exp (s d) / partitionZ b s) * Real.log (partitionZ b s) := by
    intro d
    have hbd : b d ≠ 0 := (hb d).ne'
    have hsimp : (b d * Real.exp (s d) / partitionZ b s) / b d =
        Real.exp (s d) / partitionZ b s := by
      field_simp [hbd, hZpos.ne']
    rw [hsimp, Real.log_div (Real.exp_pos (s d)).ne' hZpos.ne', Real.log_exp]
    ring
  calc
    (∑ d, b d * Real.exp (s d) / partitionZ b s * s d) -
        ∑ d, b d * Real.exp (s d) / partitionZ b s *
          Real.log (b d * Real.exp (s d) / partitionZ b s / b d)
        = ∑ d, (b d * Real.exp (s d) / partitionZ b s * s d -
            b d * Real.exp (s d) / partitionZ b s *
              Real.log (b d * Real.exp (s d) / partitionZ b s / b d)) := by
          rw [← Finset.sum_sub_distrib]
    _ = ∑ d, (b d * Real.exp (s d) / partitionZ b s) * Real.log (partitionZ b s) := by
          refine Finset.sum_congr rfl fun d _ => hpt d
    _ = (∑ d, b d * Real.exp (s d) / partitionZ b s) * Real.log (partitionZ b s) := by
          rw [← Finset.sum_mul]
    _ = Real.log (partitionZ b s) := by
          have hs := sum_gibbsProb hb s
          dsimp [gibbsProb] at hs
          rw [hs, one_mul]

end ExponentialFamily

end InfoGeometry.QuantumContext.AlignmentLogPartitionFisher
