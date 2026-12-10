/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra

/-!
# Quantum Metrology: Standard Quantum Limit (`1/N`) vs. Heisenberg Limit (`1/N²`)

Formalizes Fisher information scaling for interferometric phase estimation
with `N` probes:

1. **Single-probe phase Fisher information:**
   for a projective measurement `P₊(θ) = cos²(k θ / 2)`, `P₋(θ) = sin²(k θ / 2)`,
   compute the exact derivatives `dP₊/dθ` and `dP₋/dθ` via `HasDerivAt`,
   proving classical Fisher information `F_cl(k, θ) = k²` identically at all
   non-singular phases (`sin(k θ) ≠ 0`).
2. **Additivity & Standard Quantum Limit (SQL):**
   `N` independent single-qubit probes (`k = 1`) yield additive Fisher
   information `F_SQL(N) = N` and Cramér–Rao bound `Var(θ̂) ≥ 1 / N`.
3. **GHZ Entanglement & Heisenberg Limit (HL):**
   an `N`-qubit GHZ probe amplifies phase coupling by `k = N`, yielding
   `F_HL(N) = N²` and Heisenberg bound `Var(θ̂) ≥ 1 / N² < 1 / N` for all `N ≥ 2`.
4. **Cramér–Rao variance lower bound (`Var * F ≥ 1`)** over any discrete
   locally unbiased estimator distribution.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Quantum.QuantumMetrologyHeisenbergLimit

open Matrix
open InfoGeometry.Algebra.FiniteSpin

/-! ## 1. Pure scalar trigonometric, Fisher, and Cauchy–Schwarz helpers -/

private lemma scalar_cos_sq_plus_sin_sq (k θ : ℝ) :
    Real.cos (k * θ / 2) ^ 2 + Real.sin (k * θ / 2) ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq (k * θ / 2)

private lemma scalar_fisher_simplify {k θ : ℝ}
    (hc : Real.cos (k * θ / 2) ≠ 0) (hs : Real.sin (k * θ / 2) ≠ 0) :
    (-k * Real.sin (k * θ / 2) * Real.cos (k * θ / 2)) ^ 2 / Real.cos (k * θ / 2) ^ 2 +
        (k * Real.cos (k * θ / 2) * Real.sin (k * θ / 2)) ^ 2 / Real.sin (k * θ / 2) ^ 2 =
      k ^ 2 := by
  have hc2 : Real.cos (k * θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hs2 : Real.sin (k * θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have htrig := Real.sin_sq_add_cos_sq (k * θ / 2)
  field_simp [hc2, hs2]
  nlinarith

private lemma scalar_deriv_cos_sq_prefactor (k θ : ℝ) :
    2 * Real.cos (k * θ / 2) * (-Real.sin (k * θ / 2) * (k / 2)) =
      -k * Real.sin (k * θ / 2) * Real.cos (k * θ / 2) := by
  ring

private lemma scalar_deriv_sin_sq_prefactor (k θ : ℝ) :
    2 * Real.sin (k * θ / 2) * (Real.cos (k * θ / 2) * (k / 2)) =
      k * Real.cos (k * θ / 2) * Real.sin (k * θ / 2) := by
  ring

private lemma scalar_hl_lt_sql {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℝ) / ((N : ℝ) ^ 2) < 1 / (N : ℝ) := by
  have h1lt : 1 < N := Nat.lt_of_lt_of_le (by norm_num) hN
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.lt_trans Nat.zero_lt_one h1lt)
  have hNgt : (1 : ℝ) < N := Nat.one_lt_cast.mpr h1lt
  have hlt : (N : ℝ) < (N : ℝ) ^ 2 := by
    simpa [one_mul, sq] using mul_lt_mul_of_pos_right hNgt hNpos
  exact div_lt_div_of_pos_left (by norm_num) hNpos hlt

/-! ## 2. GHZ matrix generator non-commutativity & fringe calculus -/

/-- Phase-generator matrix `(k / 2) σ_z` on `Mat2C`. -/
def collectivePhaseGen (k : ℝ) : Mat2C :=
  ((k / 2 : ℝ) : ℂ) • !![(1 : ℂ), 0; 0, -1]

/-- Closed non-commutativity witness for `Mat2C`. -/
theorem mat2C_phaseGen_noncomm_witness :
    collectivePhaseGen 1 * !![(0 : ℂ), 1; 1, 0] ≠
      !![(0 : ℂ), 1; 1, 0] * collectivePhaseGen 1 := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [collectivePhaseGen, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Fringe outcome probability `P₊(k, θ) = cos²(k θ / 2)`. -/
def fringePlusProb (k θ : ℝ) : ℝ :=
  Real.cos (k * θ / 2) ^ 2

/-- Complementary outcome probability `P₋(k, θ) = sin²(k θ / 2)`. -/
def fringeMinusProb (k θ : ℝ) : ℝ :=
  Real.sin (k * θ / 2) ^ 2

theorem fringe_probs_sum_one (k θ : ℝ) :
    fringePlusProb k θ + fringeMinusProb k θ = 1 :=
  scalar_cos_sq_plus_sin_sq k θ

theorem fringePlusProb_hasDerivAt (k θ : ℝ) :
    HasDerivAt (fringePlusProb k) (-k * Real.sin (k * θ / 2) * Real.cos (k * θ / 2)) θ := by
  unfold fringePlusProb
  have hlin : HasDerivAt (fun x : ℝ => k * x / 2) (k / 2) θ := by
    have hx := (hasDerivAt_id θ).const_mul k
    simpa [mul_div_assoc] using hx.div_const 2
  have hcos := hlin.cos
  have hpow := hcos.pow 2
  convert hpow using 1
  simpa [pow_one] using (scalar_deriv_cos_sq_prefactor k θ).symm

theorem fringeMinusProb_hasDerivAt (k θ : ℝ) :
    HasDerivAt (fringeMinusProb k) (k * Real.cos (k * θ / 2) * Real.sin (k * θ / 2)) θ := by
  unfold fringeMinusProb
  have hlin : HasDerivAt (fun x : ℝ => k * x / 2) (k / 2) θ := by
    have hx := (hasDerivAt_id θ).const_mul k
    simpa [mul_div_assoc] using hx.div_const 2
  have hsin := hlin.sin
  have hpow := hsin.pow 2
  convert hpow using 1
  simpa [pow_one] using (scalar_deriv_sin_sq_prefactor k θ).symm

/-- Classical Fisher information `(dP₊/dθ)² / P₊ + (dP₋/dθ)² / P₋` for fringe frequency `k`. -/
def fringeFisherInfo (k θ : ℝ) : ℝ :=
  (-k * Real.sin (k * θ / 2) * Real.cos (k * θ / 2)) ^ 2 / fringePlusProb k θ +
    (k * Real.cos (k * θ / 2) * Real.sin (k * θ / 2)) ^ 2 / fringeMinusProb k θ

/-- **Exact Fringe Fisher Information Theorem:** at any regular interior phase
(`cos(kθ/2) ≠ 0` and `sin(kθ/2) ≠ 0`), `F(k, θ) = k²`. -/
theorem fringeFisherInfo_eq_sq
    {k θ : ℝ} (hc : Real.cos (k * θ / 2) ≠ 0) (hs : Real.sin (k * θ / 2) ≠ 0) :
    fringeFisherInfo k θ = k ^ 2 := by
  unfold fringeFisherInfo fringePlusProb fringeMinusProb
  exact scalar_fisher_simplify hc hs

/-! ## 3. SQL (`N`) vs. Heisenberg (`N²`) Fisher scaling and Cramér–Rao bound -/

/-- Additive Fisher information of `N` independent single-qubit (`k = 1`) probes. -/
def sqlTotalFisher (N : ℕ) (θ : ℝ) : ℝ :=
  ∑ _ : Fin N, fringeFisherInfo 1 θ

/-- Collective GHZ Fisher information of `N` entangled qubits (`k = N`). -/
def heisenbergTotalFisher (N : ℕ) (θ : ℝ) : ℝ :=
  fringeFisherInfo (N : ℝ) θ

theorem sqlTotalFisher_eq
    (N : ℕ) {θ : ℝ} (hc : Real.cos (1 * θ / 2) ≠ 0) (hs : Real.sin (1 * θ / 2) ≠ 0) :
    sqlTotalFisher N θ = N := by
  unfold sqlTotalFisher
  simp [fringeFisherInfo_eq_sq hc hs]

theorem heisenbergTotalFisher_eq
    (N : ℕ) {θ : ℝ}
    (hc : Real.cos ((N : ℝ) * θ / 2) ≠ 0) (hs : Real.sin ((N : ℝ) * θ / 2) ≠ 0) :
    heisenbergTotalFisher N θ = (N : ℝ) ^ 2 :=
  fringeFisherInfo_eq_sq hc hs

/-- **SQL vs. Heisenberg Sensitivity Separation:**
for `N ≥ 2`, the Heisenberg phase variance floor `1 / N²` is strictly smaller than
the Standard Quantum Limit `1 / N`. -/
theorem heisenberg_variance_strictly_beats_sql {N : ℕ} (hN : 2 ≤ N) :
    (1 : ℝ) / ((N : ℝ) ^ 2) < 1 / (N : ℝ) :=
  scalar_hl_lt_sql hN

/-- **Discrete Cramér–Rao Inequality:**
for any discrete probability distribution `p > 0`, score vector `s`, and unbiased
estimator deviation `u` satisfying `∑ p_i u_i = 0` and `∑ p_i u_i s_i = 1`,
`(∑ p_i u_i²) * (∑ p_i s_i²) ≥ 1`, hence `Var(u) ≥ 1 / F`. -/
theorem cramer_rao_discrete
    {m : ℕ} (p u s : Fin m → ℝ)
    (hp : ∀ i, 0 < p i)
    (hunbiased : ∑ i, p i * u i * s i = 1)
    (hFpos : 0 < ∑ i, p i * (s i) ^ 2) :
    1 / (∑ i, p i * (s i) ^ 2) ≤ ∑ i, p i * (u i) ^ 2 := by
  have hcs :
      (∑ i, (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * s i)) ^ 2 ≤
        (∑ i, (Real.sqrt (p i) * u i) ^ 2) * (∑ i, (Real.sqrt (p i) * s i) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (p i) * u i) (fun i => Real.sqrt (p i) * s i)
  have h1 :
      (∑ i, (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * s i)) = 1 := by
    have hpt :
        (fun i => (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * s i)) =
          fun i => p i * u i * s i := by
      funext i
      have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i :=
        Real.mul_self_sqrt (le_of_lt (hp i))
      calc
        (Real.sqrt (p i) * u i) * (Real.sqrt (p i) * s i)
            = (Real.sqrt (p i) * Real.sqrt (p i)) * u i * s i := by ring
        _ = p i * u i * s i := by rw [hsq]
    rw [hpt, hunbiased]
  have h2 :
      (∑ i, (Real.sqrt (p i) * u i) ^ 2) = ∑ i, p i * (u i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    have hsq : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (le_of_lt (hp i))
    calc
      (Real.sqrt (p i) * u i) ^ 2 = Real.sqrt (p i) ^ 2 * (u i) ^ 2 := by ring
      _ = p i * (u i) ^ 2 := by rw [hsq]
  have h3 :
      (∑ i, (Real.sqrt (p i) * s i) ^ 2) = ∑ i, p i * (s i) ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    have hsq : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (le_of_lt (hp i))
    calc
      (Real.sqrt (p i) * s i) ^ 2 = Real.sqrt (p i) ^ 2 * (s i) ^ 2 := by ring
      _ = p i * (s i) ^ 2 := by rw [hsq]
  rw [h1, h2, h3] at hcs
  have hge : 1 ≤ (∑ i, p i * (u i) ^ 2) * (∑ i, p i * (s i) ^ 2) := by
    simpa using hcs
  exact (div_le_iff₀ hFpos).mpr hge

end InfoGeometry.Quantum.QuantumMetrologyHeisenbergLimit
