/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.Modular.ModularBernoulliTodd

set_option autoImplicit false

namespace InfoGeometry.Canonical.ModularDrazinApplicationsBridge

open scoped BigOperators

noncomputable section

/-! ## Use 1: Singularity-Free Lie-Group Differentiation (`dexp` / `dexp⁻¹`) -/

/-- On any nilpotent sector `N^k = 0` (`k ≥ 2`), the truncated `exprel` and `bernoulli`
    operators are exact two-sided inverses and `todd - bernoulli = N` without any `0/0` cutoff. -/
theorem lie_magnus_drazin_inversion {A : Type*} [Ring A] [Algebra ℚ A]
    (N : A) {k : ℕ} (hk : 2 ≤ k) (hN : N ^ k = 0) :
    InfoGeometry.Modular.nilpotentBernoulli N k * InfoGeometry.Modular.nilpotentExprel N k = 1 ∧
      InfoGeometry.Modular.nilpotentExprel N k * InfoGeometry.Modular.nilpotentBernoulli N k = 1 ∧
      InfoGeometry.Modular.nilpotentTodd N k - InfoGeometry.Modular.nilpotentBernoulli N k = N :=
  ⟨InfoGeometry.Modular.nilpotentBernoulli_mul_exprel N (by omega) hN,
    InfoGeometry.Modular.nilpotentExprel_mul_bernoulli N (by omega) hN,
    InfoGeometry.Modular.nilpotentTodd_sub_bernoulli N hk⟩

/-! ## Use 2: Cutoff-Free Quantum BKM Metric & Cramér–Rao Bound -/

/-- Positive relative BKM susceptibility kernel `K(p, q)_{ij} = q_j * exprel(log p_i - log q_j)`. -/
def bkmKernel {ι : Type*} (p q : ι → ℝ) (m : ι × ι) : ℝ :=
  q m.2 * InfoGeometry.Modular.exprel (Real.log (p m.1) - Real.log (q m.2))

theorem bkmKernel_pos {ι : Type*} {p q : ι → ℝ} (hq : ∀ i, 0 < q i) (m : ι × ι) :
    0 < bkmKernel p q m :=
  mul_pos (hq m.2) (InfoGeometry.Modular.exprel_pos _)

@[simp] theorem bkmKernel_diag {ι : Type*} (p : ι → ℝ) (i : ι) :
    bkmKernel p p (i, i) = p i := by
  simp [bkmKernel]

/-- Exact left-Todd / right-Bernoulli inverse of the BKM kernel without ε-regularization. -/
theorem bkmKernel_inv_bernoulli_todd {ι : Type*} {p q : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (m : ι × ι) :
    (bkmKernel p q m)⁻¹ =
        InfoGeometry.Modular.dexpInv (Real.log (p m.1) - Real.log (q m.2)) * (q m.2)⁻¹ ∧
      InfoGeometry.Modular.dexpInv (Real.log (p m.1) - Real.log (q m.2)) * (q m.2)⁻¹ =
        InfoGeometry.Modular.todd (Real.log (p m.1) - Real.log (q m.2)) * (p m.1)⁻¹ := by
  refine ⟨?_, ?_⟩
  · unfold bkmKernel InfoGeometry.Modular.dexpInv
    rw [mul_inv_rev]
  · unfold InfoGeometry.Modular.todd
    rw [Real.exp_sub, Real.exp_log (hp m.1), Real.exp_log (hq m.2)]
    have hp_ne : p m.1 ≠ 0 := ne_of_gt (hp m.1)
    have hq_ne : q m.2 ≠ 0 := ne_of_gt (hq m.2)
    field_simp

/-- Cutoff-free BKM Cramér–Rao inequality: for any unbiased dual pair `∑ m, v m * a m = 1`,
    `1 ≤ (∑ m, K_m v_m²) * (∑ m, K_m⁻¹ a_m²)`. -/
theorem bkm_cramer_rao_bound {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hq : ∀ i, 0 < q i) (v a : ι × ι → ℝ)
    (hunbiased : ∑ m : ι × ι, v m * a m = 1) :
    1 ≤ (∑ m : ι × ι, bkmKernel p q m * (v m) ^ 2) *
          (∑ m : ι × ι, (bkmKernel p q m)⁻¹ * (a m) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun m => Real.sqrt (bkmKernel p q m) * v m)
    (fun m => Real.sqrt ((bkmKernel p q m)⁻¹) * a m)
  have hprod :
      (∑ m : ι × ι,
          (Real.sqrt (bkmKernel p q m) * v m) * (Real.sqrt ((bkmKernel p q m)⁻¹) * a m)) = 1 := by
    calc
      (∑ m : ι × ι,
          (Real.sqrt (bkmKernel p q m) * v m) * (Real.sqrt ((bkmKernel p q m)⁻¹) * a m))
          = ∑ m : ι × ι, v m * a m := by
              refine Finset.sum_congr rfl fun m _ => ?_
              have hK : 0 < bkmKernel p q m := bkmKernel_pos hq m
              have hsq : Real.sqrt (bkmKernel p q m) * Real.sqrt ((bkmKernel p q m)⁻¹) = 1 := by
                rw [← Real.sqrt_mul hK.le, mul_inv_cancel₀ hK.ne', Real.sqrt_one]
              calc
                (Real.sqrt (bkmKernel p q m) * v m) * (Real.sqrt ((bkmKernel p q m)⁻¹) * a m)
                    = (Real.sqrt (bkmKernel p q m) * Real.sqrt ((bkmKernel p q m)⁻¹)) *
                        (v m * a m) := by ring
                _ = v m * a m := by rw [hsq, one_mul]
      _ = 1 := hunbiased
  rw [hprod, one_pow] at hcs
  have hleft :
      (∑ m : ι × ι, (Real.sqrt (bkmKernel p q m) * v m) ^ 2) =
        ∑ m : ι × ι, bkmKernel p q m * (v m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, Real.sq_sqrt (bkmKernel_pos hq m).le]
  have hright :
      (∑ m : ι × ι, (Real.sqrt ((bkmKernel p q m)⁻¹) * a m) ^ 2) =
        ∑ m : ι × ι, (bkmKernel p q m)⁻¹ * (a m) ^ 2 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_pow, Real.sq_sqrt (inv_pos.mpr (bkmKernel_pos hq m)).le]
  rwa [hleft, hright] at hcs

/-! ## Use 3: Canonical Gibbs Partition, Massieu Potential, & Susceptibility -/

/-- Canonical partition function `Z(β) = ∑_{i ∈ E} e^{-β ε_i}`. -/
def partitionZ {ι : Type*} (E : Finset ι) (ε : ι → ℝ) (β : ℝ) : ℝ :=
  ∑ i ∈ E, Real.exp (-β * ε i)

/-- Massieu potential `Ψ(β) = log Z(β)`. -/
def massieuΨ {ι : Type*} (E : Finset ι) (ε : ι → ℝ) (β : ℝ) : ℝ :=
  Real.log (partitionZ E ε β)

/-- Gibbs mean energy `U(β) = (∑ ε_i e^{-β ε_i}) / Z(β)`. -/
def meanE {ι : Type*} (E : Finset ι) (ε : ι → ℝ) (β : ℝ) : ℝ :=
  (∑ i ∈ E, ε i * Real.exp (-β * ε i)) / partitionZ E ε β

/-- Canonical susceptibility / energy variance `Var_β(ε)`. -/
def gibbsVariance {ι : Type*} (E : Finset ι) (ε : ι → ℝ) (β : ℝ) : ℝ :=
  (∑ i ∈ E, (ε i - meanE E ε β) ^ 2 * Real.exp (-β * ε i)) / partitionZ E ε β

theorem partitionZ_pos {ι : Type*} {E : Finset ι} (hE : E.Nonempty) (ε : ι → ℝ) (β : ℝ) :
    0 < partitionZ E ε β :=
  Finset.sum_pos (fun _i _ => Real.exp_pos _) hE

theorem gibbsVariance_nonneg {ι : Type*} {E : Finset ι} (hE : E.Nonempty) (ε : ι → ℝ) (β : ℝ) :
    0 ≤ gibbsVariance E ε β := by
  unfold gibbsVariance
  exact div_nonneg
    (Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    (partitionZ_pos hE ε β).le

/-- Exact thermodynamic Legendre identity `Ψ'(β) = -U(β)`. -/
theorem massieuΨ_hasDerivAt {ι : Type*} {E : Finset ι} (hE : E.Nonempty)
    (ε : ι → ℝ) (β : ℝ) :
    HasDerivAt (massieuΨ E ε) (-meanE E ε β) β := by
  have hZ : HasDerivAt (partitionZ E ε) (-(∑ i ∈ E, ε i * Real.exp (-β * ε i))) β := by
    unfold partitionZ
    have hterm : ∀ i ∈ E,
        HasDerivAt (fun b : ℝ => Real.exp (-b * ε i)) (-ε i * Real.exp (-β * ε i)) β := by
      intro i _
      have hlin : HasDerivAt (fun b : ℝ => -b * ε i) (-1 * ε i) β :=
        (hasDerivAt_id β).neg.mul_const (ε i)
      exact hlin.exp.congr_deriv (by ring)
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hlog := hZ.log (partitionZ_pos hE ε β).ne'
  refine hlog.congr_deriv ?_
  unfold meanE
  ring

/-- Exact susceptibility-variance identity `(-U)'(β) = Var_β(ε) ≥ 0`. -/
theorem neg_meanE_hasDerivAt {ι : Type*} {E : Finset ι} (hE : E.Nonempty)
    (ε : ι → ℝ) (β : ℝ) :
    HasDerivAt (fun b => -meanE E ε b) (gibbsVariance E ε β) β := by
  have hZ : HasDerivAt (partitionZ E ε) (-(∑ i ∈ E, ε i * Real.exp (-β * ε i))) β := by
    unfold partitionZ
    have hterm : ∀ i ∈ E,
        HasDerivAt (fun b : ℝ => Real.exp (-b * ε i)) (-ε i * Real.exp (-β * ε i)) β := by
      intro i _
      have hlin : HasDerivAt (fun b : ℝ => -b * ε i) (-1 * ε i) β :=
        (hasDerivAt_id β).neg.mul_const (ε i)
      exact hlin.exp.congr_deriv (by ring)
    have hsum := HasDerivAt.fun_sum hterm
    refine hsum.congr_deriv ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hnum : HasDerivAt (fun b => -∑ i ∈ E, ε i * Real.exp (-b * ε i))
      (∑ i ∈ E, (ε i) ^ 2 * Real.exp (-β * ε i)) β := by
    have hterm : ∀ i ∈ E,
        HasDerivAt (fun b : ℝ => -(ε i * Real.exp (-b * ε i)))
          ((ε i) ^ 2 * Real.exp (-β * ε i)) β := by
      intro i _
      have hlin : HasDerivAt (fun b : ℝ => -b * ε i) (-1 * ε i) β :=
        (hasDerivAt_id β).neg.mul_const (ε i)
      have hexp := ((Real.hasDerivAt_exp (-β * ε i)).comp β hlin).const_mul (ε i)
      exact hexp.neg.congr_deriv (by ring)
    have hsum := HasDerivAt.fun_sum hterm
    convert hsum using 1
    ext b
    simp [Finset.sum_neg_distrib]
  have hdiv := hnum.div hZ (partitionZ_pos hE ε β).ne'
  have hfun : (fun b => -meanE E ε b) =
      fun b => (-∑ i ∈ E, ε i * Real.exp (-b * ε i)) / partitionZ E ε b := by
    ext b; unfold meanE; ring
  rw [hfun]
  convert hdiv using 1
  have hZpos : partitionZ E ε β ≠ 0 := (partitionZ_pos hE ε β).ne'
  have hvar_expand :
      (∑ i ∈ E, (ε i - meanE E ε β) ^ 2 * Real.exp (-β * ε i)) =
        (∑ i ∈ E, (ε i) ^ 2 * Real.exp (-β * ε i)) -
          (meanE E ε β) ^ 2 * partitionZ E ε β := by
    have hterm : ∀ i ∈ E,
        (ε i - meanE E ε β) ^ 2 * Real.exp (-β * ε i) =
          (ε i) ^ 2 * Real.exp (-β * ε i) -
            2 * meanE E ε β * (ε i * Real.exp (-β * ε i)) +
            (meanE E ε β) ^ 2 * Real.exp (-β * ε i) := by
      intro i _; ring
    simp only [neg_mul] at hterm ⊢
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hmean : ∑ i ∈ E, ε i * Real.exp (-(β * ε i)) = meanE E ε β * partitionZ E ε β := by
      unfold meanE partitionZ
      simp only [neg_mul]
      rw [div_mul_cancel₀ _ (by simpa [partitionZ, neg_mul] using hZpos)]
    have hZeq : partitionZ E ε β = ∑ i ∈ E, Real.exp (-(β * ε i)) := by
      unfold partitionZ; simp only [neg_mul]
    rw [hmean, ← hZeq]
    ring
  unfold gibbsVariance
  simp only [neg_mul] at hvar_expand ⊢
  rw [hvar_expand]
  have hmean : ∑ i ∈ E, ε i * Real.exp (-(β * ε i)) = meanE E ε β * partitionZ E ε β := by
    unfold meanE partitionZ
    simp only [neg_mul]
    rw [div_mul_cancel₀ _ (by simpa [partitionZ, neg_mul] using hZpos)]
  simp only [neg_mul] at hZ hnum hdiv ⊢
  have hZeq : partitionZ E ε β = ∑ i ∈ E, Real.exp (-(β * ε i)) := by
    unfold partitionZ; simp only [neg_mul]
  rw [hmean]
  field_simp [hZpos]
  have hcomm : ∀ x, Real.exp (-(ε x * β)) = Real.exp (-(β * ε x)) := fun x => by rw [mul_comm]
  simp only [hcomm]

/-! ## Use 4: Unweighted Trace Cancellation Theorem (Dead-End Elimination) -/

/-- The full unweighted trace of any antisymmetric relative modular generator
    `G_{ij} = f_i - f_j` vanishes identically. -/
theorem unweighted_rel_generator_trace_zero {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, (f i - f j) = 0 := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, sub_self]

/-- Because `todd(x) - dexpInv(x) = x` and the unweighted trace of `f_i - f_j` vanishes,
    `Tr(Td(G)) = Tr(dexp⁻¹(G))` unconditionally on the full unweighted spectrum. -/
theorem unweighted_todd_eq_bernoulli_trace {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, InfoGeometry.Modular.todd (f i - f j) =
      ∑ i : ι, ∑ j : ι, InfoGeometry.Modular.dexpInv (f i - f j) := by
  apply sub_eq_zero.mp
  calc
    (∑ i : ι, ∑ j : ι, InfoGeometry.Modular.todd (f i - f j)) -
        (∑ i : ι, ∑ j : ι, InfoGeometry.Modular.dexpInv (f i - f j))
        = ∑ i : ι, ∑ j : ι,
            (InfoGeometry.Modular.todd (f i - f j) - InfoGeometry.Modular.dexpInv (f i - f j)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_sub_distrib]
    _ = ∑ i : ι, ∑ j : ι, (f i - f j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          exact InfoGeometry.Modular.todd_sub_dexpInv (f i - f j)
    _ = 0 := unweighted_rel_generator_trace_zero f

end

end InfoGeometry.Canonical.ModularDrazinApplicationsBridge
