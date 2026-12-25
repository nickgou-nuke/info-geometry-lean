/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Analysis.BipolarLogDifferential
import InfoGeometry.Clifford.RealDiracMassExtensions
import InfoGeometry.Arithmetic.PrimeParityLogit
import InfoGeometry.Algebra.ShearMonodromy

/-!
# Logistic Coordinates and Noncommutative KZ Transport

Connects the two-letter Knizhnik--Zamolodchikov differential `A dp/p + B dp/(1-p)`
with the probability-weighted generator `((1 - p) • A + p • B) ds` under the
logistic coordinate `p = σ(s)`, `s = logit(p)`:

1. `hasDerivAt_logistic`: `d/ds σ(s) = σ(s) * (1 - σ(s))`.
2. `kz_logit_coeff_zero` / `kz_logit_coeff_one`: `(1 - p) * dlog01 p = 1 / p`
   and `p * dlog01 p = 1 / (1 - p)` on `p ∈ punctured01`.
3. `mixture_bracket`: `[H(p), H(q)] = (q - p) • [X, Y]` for
   `H(p) = (1 - p) • X + p • Y`.
4. `mixture_commute_iff` and `mixture_pauli_bracket`.
-/

noncomputable section

namespace InfoGeometry.Canonical.LogitKZTransport

open InfoGeometry.Analysis.BipolarLogDifferential
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Arithmetic.PrimeParityLogit

section LogisticDeriv

/-- Derivative of the binary logistic map `σ(s) = σ(s) * (1 - σ(s))`. -/
theorem hasDerivAt_logistic (s : ℝ) :
    HasDerivAt logistic (logistic s * (1 - logistic s)) s := by
  have hexp : HasDerivAt Real.exp (Real.exp s) s := Real.hasDerivAt_exp s
  have hden : HasDerivAt (fun x : ℝ => 1 + Real.exp x) (Real.exp s) s :=
    hexp.const_add (1 : ℝ)
  have hdiv := hexp.div hden (one_add_exp_pos s).ne'
  refine hdiv.congr_deriv ?_
  dsimp [logistic]
  have hpos : 1 + Real.exp s ≠ 0 := (one_add_exp_pos s).ne'
  field_simp [hpos]

/-- Logistic coordinate converts `1 / p` into `(1 - p) * dlog01 p`. -/
theorem kz_logit_coeff_zero {p : ℂ} (hp : p ∈ InfoGeometry.Analysis.BipolarCrossRatioLog.punctured01) :
    (1 - p) * dlog01 p = 1 / p := by
  rw [dlog01_eq_one_div_mul hp]
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  field_simp [hp0, h1p]

/-- Logistic coordinate converts `1 / (1 - p)` into `p * dlog01 p`. -/
theorem kz_logit_coeff_one {p : ℂ} (hp : p ∈ InfoGeometry.Analysis.BipolarCrossRatioLog.punctured01) :
    p * dlog01 p = 1 / (1 - p) := by
  rw [dlog01_eq_one_div_mul hp]
  rcases hp with ⟨hp0, hp1⟩
  have h1p : 1 - p ≠ 0 := sub_ne_zero.mpr hp1.symm
  field_simp [hp0, h1p]

end LogisticDeriv

section NoncommutativeMixture

/-- Ring commutator `[X, Y] = X * Y - Y * X`. -/
def bracket {R : Type*} [Ring R] (X Y : R) : R :=
  X * Y - Y * X

/-- Convex/affine operator mixture `(1 - p) • X + p • Y`. -/
def mixture {R : Type*} [AddCommGroup R] [Module ℝ R] (X Y : R) (p : ℝ) : R :=
  (1 - p) • X + p • Y

/-- Exact curvature / commutator law for two-letter KZ mixtures at distinct times. -/
theorem mixture_bracket {R : Type*} [Ring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (X Y : R) (p q : ℝ) :
    bracket (mixture X Y p) (mixture X Y q) = (q - p) • bracket X Y := by
  have hexpand : ∀ u v : ℝ,
      ((1 - u) • X + u • Y) * ((1 - v) • X + v • Y) =
        ((1 - u) * (1 - v)) • (X * X) + ((1 - u) * v) • (X * Y) +
          (u * (1 - v)) • (Y * X) + (u * v) • (Y * Y) := by
    intro u v
    rw [add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm (1 - v) (1 - u), mul_comm v (1 - u), mul_comm (1 - v) u, mul_comm v u]
    abel
  dsimp [bracket, mixture]
  rw [hexpand p q, hexpand q p]
  have hxx : ((1 - p) * (1 - q)) • (X * X) = ((1 - q) * (1 - p)) • (X * X) := by
    rw [mul_comm (1 - p) (1 - q)]
  have hyy : (p * q) • (Y * Y) = (q * p) • (Y * Y) := by
    rw [mul_comm p q]
  have hxy : ((1 - p) * q) • (X * Y) - ((1 - q) * p) • (X * Y) = (q - p) • (X * Y) := by
    rw [← sub_smul]
    congr 1
    ring
  have hyx : (p * (1 - q)) • (Y * X) - (q * (1 - p)) • (Y * X) = -((q - p) • (Y * X)) := by
    rw [← sub_smul, ← neg_smul]
    congr 1
    ring
  rw [hxx, hyy]
  calc
    ((1 - q) * (1 - p)) • (X * X) + ((1 - p) * q) • (X * Y) +
        (p * (1 - q)) • (Y * X) + (q * p) • (Y * Y) -
      (((1 - q) * (1 - p)) • (X * X) + ((1 - q) * p) • (X * Y) +
        (q * (1 - p)) • (Y * X) + (q * p) • (Y * Y))
        = (((1 - p) * q) • (X * Y) - ((1 - q) * p) • (X * Y)) +
            ((p * (1 - q)) • (Y * X) - (q * (1 - p)) • (Y * X)) := by abel
    _ = (q - p) • (X * Y - Y * X) := by rw [hxy, hyx, smul_sub]; abel

/-- Two distinct-time mixtures commute iff the underlying KZ letters commute. -/
theorem mixture_commute_iff {R : Type*} [Ring R] [Module ℝ R]
    [IsScalarTower ℝ R R] [SMulCommClass ℝ R R] (X Y : R) {p q : ℝ} (hpq : p ≠ q) :
    bracket (mixture X Y p) (mixture X Y q) = 0 ↔ bracket X Y = 0 := by
  rw [mixture_bracket]
  constructor
  · intro h
    have hne : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
    have h1 := congrArg (fun z : R => (q - p)⁻¹ • z) h
    simpa [smul_smul, inv_mul_cancel₀ hne] using h1
  · intro h
    rw [h, smul_zero]

/-- Explicit Pauli specialization: `[H(p), H(q)] = 2 * (q - p) • massJ`. -/
theorem mixture_pauli_bracket (p q : ℝ) :
    bracket (mixture sigmaZ sigmaX p) (mixture sigmaZ sigmaX q) = (2 * (q - p)) • massJ := by
  rw [mixture_bracket]
  have hbr : bracket sigmaZ sigmaX = (2 : ℝ) • massJ := by
    dsimp [bracket]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sigmaZ, sigmaX, massJ, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hbr, smul_smul, mul_comm (q - p) 2]

/-- Left-trivialized algebraic Maurer--Cartan discrepancy `d X - U⁻¹ * d U`. -/
def maurerCartanLeft {R : Type*} [Ring R] (d : R → R) (X : R) (U : Rˣ) : R :=
  d X - (↑U⁻¹ : R) * d U

/-- Right-trivialized algebraic Maurer--Cartan discrepancy `d X - d U * U⁻¹`. -/
def maurerCartanRight {R : Type*} [Ring R] (d : R → R) (X : R) (U : Rˣ) : R :=
  d X - d U * (↑U⁻¹ : R)

/-- The asymmetry between left and right algebraic differential discrepancies equals
the commutator `[d U, U⁻¹]`. -/
theorem maurerCartan_left_sub_right {R : Type*} [Ring R]
    (d : R → R) (X : R) (U : Rˣ) :
    maurerCartanLeft d X U - maurerCartanRight d X U = bracket (d U) (↑U⁻¹ : R) := by
  dsimp [maurerCartanLeft, maurerCartanRight, bracket]
  abel

/-- Socratic idempotence defect `A(T) = T^2 - T`. -/
def idempotenceDefect {R : Type*} [Ring R] (T : R) : R :=
  T ^ 2 - T

theorem idempotenceDefect_eq_zero_iff {R : Type*} [Ring R] (T : R) :
    idempotenceDefect T = 0 ↔ T ^ 2 = T :=
  sub_eq_zero

theorem idempotenceDefect_sigmaZ :
    idempotenceDefect sigmaZ = (1 : Mat2R) - sigmaZ := by
  rw [idempotenceDefect, sq, pauli_real_relations.2.2.2.1]

theorem idempotenceDefect_massJ :
    idempotenceDefect massJ = -((1 : Mat2R) + massJ) := by
  rw [idempotenceDefect, sq, pauli_real_relations.2.2.2.2.2.1]
  abel

theorem idempotenceDefect_of_sq_eq_zero {R : Type*} [Ring R] {N : R} (hN : N ^ 2 = 0) :
    idempotenceDefect N = -N := by
  rw [idempotenceDefect, hN, zero_sub]

/-- Specialization of the KZ probability-weighted mixture to the Bost--Connes prime
valuation logistic time `s = -β * log r`. -/
theorem prime_time {R : Type*} [AddCommGroup R] [Module ℝ R]
    (X Y : R) {r : ℕ} (hr : r.Prime) {β : ℝ} (hβ : 1 < β) :
    mixture X Y (logistic (-β * Real.log r)) =
      (1 - primeOddMass r β) • X + primeOddMass r β • Y := by
  rw [← primeOddMass_eq_logistic hr hβ, mixture]

/-- Specialization of the KZ probability-weighted mixture to the shear monodromy
spectral boost time `s = 2 * log λ₊`. -/
theorem shear_time {R : Type*} [AddCommGroup R] [Module ℝ R] (X Y : R) :
    mixture X Y (logistic (2 * Real.log InfoGeometry.Algebra.ShearMonodromy.lambdaPlus)) =
      (InfoGeometry.Algebra.ShearMonodromy.lambdaMinus / 3) • X +
        (InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3) • Y := by
  have hp0 : 0 < InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 :=
    div_pos InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_pos (by norm_num)
  have hpm1 : 1 - InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 =
      InfoGeometry.Algebra.ShearMonodromy.lambdaMinus / 3 := by
    linarith [InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_add_lambdaMinus]
  have hp1 : InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 < 1 := by
    have hmp : 0 < InfoGeometry.Algebra.ShearMonodromy.lambdaMinus / 3 := by
      dsimp [InfoGeometry.Algebra.ShearMonodromy.lambdaMinus]
      have hsq : Real.sqrt 5 < 3 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num),
          Real.sqrt_nonneg 5]
      linarith
    linarith
  have hlog : logistic (2 * Real.log InfoGeometry.Algebra.ShearMonodromy.lambdaPlus) =
      InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 := by
    rw [← InfoGeometry.Algebra.ShearMonodromy.spectral_logit, logit, hpm1,
      logistic_eq_one_div_one_add_exp_neg]
    have hfrac : InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 /
        (InfoGeometry.Algebra.ShearMonodromy.lambdaMinus / 3) > 0 := div_pos hp0 (by linarith)
    rw [Real.exp_neg, Real.exp_log hfrac, inv_div]
    have hden : 1 + (InfoGeometry.Algebra.ShearMonodromy.lambdaMinus / 3) /
        (InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3) =
        3 / InfoGeometry.Algebra.ShearMonodromy.lambdaPlus := by
      have h3 : (3 : ℝ) ≠ 0 := by norm_num
      have hlp : InfoGeometry.Algebra.ShearMonodromy.lambdaPlus ≠ 0 :=
        InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_pos.ne'
      field_simp [h3, hlp]
      linarith [InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_add_lambdaMinus]
    rw [hden, one_div_div]
  rw [hlog, mixture, hpm1]

section PulledBackConnection

variable {R : Type*} [AddCommGroup R] [Module ℝ R]

/-- The two-letter connection coefficient before the logistic pullback. -/
def coefficient (X Y : R) (p : ℝ) : R := p⁻¹ • X + (1 - p)⁻¹ • Y

/-- Pulling `X dp/p + Y dp/(1-p)` back by the logistic coordinate gives the
probability-weighted mixture already used in this file. -/
theorem pullback (X Y : R) (s : ℝ) :
    deriv logistic s • coefficient X Y (logistic s) = mixture X Y (logistic s) := by
  have hp : logistic s ≠ 0 := (logistic_pos s).ne'
  have hq : 1 - logistic s ≠ 0 := (sub_pos.mpr (logistic_lt_one s)).ne'
  rw [(hasDerivAt_logistic s).deriv, coefficient, smul_add, smul_smul,
    smul_smul, mixture, mul_inv_cancel_right₀ hq,
    mul_comm (logistic s), mul_inv_cancel_right₀ hp]

/-- The logistic pullback at a prime energy is the mixture weighted by the
factorization-indexed odd-valuation mass. -/
theorem prime_time_pullback (X Y : R) (p : ℕ+) (hp : Nat.Prime p)
    {β : ℝ} (hβ : 1 < β) :
    let s := -β * Real.log (p : ℝ)
    deriv logistic s • coefficient X Y (logistic s) =
      mixture X Y (∑' n, oddWeight p β n) := by
  dsimp only
  rw [pullback, odd_mass p hp hβ]

/-- A mixture of one letter with itself is unchanged. -/
theorem equal_generators (X : R) (p : ℝ) : mixture X X p = X := by
  rw [mixture, ← add_smul, sub_add_cancel, one_smul]

end PulledBackConnection

section NoncommutativePulledBackConnection

variable {R : Type*} [Ring R] [Algebra ℝ R]

/-- At distinct logistic times, the mixtures commute exactly when their two
underlying letters commute. -/
theorem distinct_times_commute_iff (X Y : R) {s t : ℝ} (hst : s ≠ t) :
    Commute (mixture X Y (logistic s)) (mixture X Y (logistic t)) ↔ Commute X Y := by
  have hpq : logistic s ≠ logistic t := by
    intro h
    apply hst
    calc
      s = logit (logistic s) := (logit_logistic s).symm
      _ = logit (logistic t) := congrArg logit h
      _ = t := logit_logistic t
  have hcomm (a b : R) : Commute a b ↔ bracket a b = 0 := by
    unfold bracket
    rw [sub_eq_zero]
    rfl
  constructor
  · intro h
    apply (hcomm X Y).mpr
    apply (mixture_commute_iff X Y hpq).mp
    exact (hcomm _ _).mp h
  · intro h
    apply (hcomm _ _).mpr
    apply (mixture_commute_iff X Y hpq).mpr
    exact (hcomm X Y).mp h

end NoncommutativePulledBackConnection

/-- Pauli specialization of the two-time commutator law. -/
theorem pauli_bracket (p q : ℝ) :
    bracket (mixture sigmaZ sigmaX p) (mixture sigmaZ sigmaX q) =
      (2 * (q - p)) • massJ := by
  exact mixture_pauli_bracket p q

end NoncommutativeMixture

end InfoGeometry.Canonical.LogitKZTransport
