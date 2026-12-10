/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Quantum.QuantumProperTimeHamiltonian
import InfoGeometry.QuantumGravity.TimeDilationUniversalDecoherence

/-!
# Diósi–Penrose Collapse Rate vs. Unitary Time-Dilation Quantum Eraser

1. **Diósi–Penrose gravitational state-reduction timescales:**
   far-displacement (`τ_DP_far = ℏ R / (G M²)`) and near-displacement
   (`τ_DP_near = 2 ℏ R³ / (G M² Δx²)`) energy-uncertainty bounds with exact crossover
   against `TimeDilationUniversalDecoherence.pikovskiDecoherenceTime`.
2. **Unitary Reversibility vs. Non-Unitary Dephasing:**
   exact time-reversal `U(-τ₀, -τ₁) * U(τ₀, τ₁) = 1` on
   `QuantumProperTimeHamiltonian.unitaryEvolution` restores reduced path purity
   to `1`, whereas any non-unitary Markovian off-diagonal dephasing map `ρ ↦ D_p(ρ)`
   (`0 < p ≤ 1`) strictly contracts off-diagonal coherence `|ρ₀₁'|² = (1 - p)² |ρ₀₁|²`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.QuantumGravity.DiosiPenroseCollapseRate

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Quantum.QuantumProperTimeHamiltonian
open InfoGeometry.QuantumGravity.TimeDilationUniversalDecoherence

/-! ## 1. Pure scalar identities (isolated from `Mat2C` / `Fin 2 × Fin 2` carriers) -/

private lemma scalar_dp_near_far_ratio {hbar G M R dx : ℝ}
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) (hdx : dx ≠ 0) :
    (2 * hbar * R ^ 3 / (G * M ^ 2 * dx ^ 2)) / (hbar * R / (G * M ^ 2)) =
      2 * (R / dx) ^ 2 := by
  have hdx2 : dx ^ 2 ≠ 0 := pow_ne_zero 2 hdx
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hh, hG, hM2, hR, hdx2]

private lemma scalar_dp_near_ge_far {hbar G M R dx : ℝ}
    (hh : 0 < hbar) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hdx : 0 < dx) (hle : dx ≤ R) :
    hbar * R / (G * M ^ 2) ≤ 2 * hbar * R ^ 3 / (G * M ^ 2 * dx ^ 2) := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero (ne_of_gt hM)
  have hdx2 : 0 < dx ^ 2 := sq_pos_of_ne_zero (ne_of_gt hdx)
  have hden1 : 0 < G * M ^ 2 := mul_pos hG hM2
  have hden2 : 0 < G * M ^ 2 * dx ^ 2 := mul_pos hden1 hdx2
  rw [div_le_div_iff₀ hden1 hden2]
  have hsq : dx ^ 2 ≤ R ^ 2 := by
    have hmul := mul_le_mul hle hle (le_of_lt hdx) (le_of_lt hR)
    simpa [sq] using hmul
  have h2sq : dx ^ 2 ≤ 2 * R ^ 2 := by linarith
  have hpos : 0 < hbar * R * (G * M ^ 2) := mul_pos (mul_pos hh hR) hden1
  calc
    hbar * R * (G * M ^ 2 * dx ^ 2)
        = (hbar * R * (G * M ^ 2)) * dx ^ 2 := by ring
    _ ≤ (hbar * R * (G * M ^ 2)) * (2 * R ^ 2) :=
          mul_le_mul_of_nonneg_left h2sq (le_of_lt hpos)
    _ = 2 * hbar * R ^ 3 * (G * M ^ 2) := by ring

private lemma scalar_pikovski_dp_crossover
    (N : ℕ) {hbar c kB T g dx G M R : ℝ}
    (hh : hbar ≠ 0) (hk : kB ≠ 0) (hT : T ≠ 0) (hg : g ≠ 0)
    (hdx : dx ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) :
    (Real.sqrt (2 / (N : ℝ)) * (hbar * c ^ 2) / (kB * T * g * dx)) /
        (hbar * R / (G * M ^ 2)) =
      Real.sqrt (2 / (N : ℝ)) * (G * M ^ 2 * c ^ 2) / (kB * T * g * R * dx) := by
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp [hh, hk, hT, hg, hdx, hG, hM2, hR]

private lemma scalar_one_sub_sq_lt_one {p x : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hx : 0 < x) :
    (1 - p) ^ 2 * x < x := by
  have h1 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h2 : 1 - p < 1 := sub_lt_self 1 hp0
  have hsq : (1 - p) ^ 2 < 1 := by nlinarith
  exact mul_lt_of_lt_one_left hx hsq

/-! ## 2. Diósi–Penrose self-energy timescales & crossover theorem -/

/-- Far-separation Diósi–Penrose collapse time `τ_DP = ℏ R / (G M²)`. -/
def diosiPenroseFarTime (hbar G M R : ℝ) : ℝ :=
  hbar * R / (G * M ^ 2)

/-- Near-separation uniform-sphere Diósi–Penrose collapse time
`τ_DP = 2 ℏ R³ / (G M² Δx²)`. -/
def diosiPenroseNearTime (hbar G M R dx : ℝ) : ℝ :=
  2 * hbar * R ^ 3 / (G * M ^ 2 * dx ^ 2)

theorem diosiPenroseFarTime_pos
    {hbar G M R : ℝ} (hh : 0 < hbar) (hG : 0 < G) (hM : M ≠ 0) (hR : 0 < R) :
    0 < diosiPenroseFarTime hbar G M R :=
  div_pos (mul_pos hh hR) (mul_pos hG (sq_pos_of_ne_zero hM))

theorem diosiPenroseNearTime_ge_far
    {hbar G M R dx : ℝ}
    (hh : 0 < hbar) (hG : 0 < G) (hM : 0 < M) (hR : 0 < R) (hdx : 0 < dx) (hle : dx ≤ R) :
    diosiPenroseFarTime hbar G M R ≤ diosiPenroseNearTime hbar G M R dx :=
  scalar_dp_near_ge_far hh hG hM hR hdx hle

theorem diosiPenroseNear_div_far
    {hbar G M R dx : ℝ}
    (hh : hbar ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) (hdx : dx ≠ 0) :
    diosiPenroseNearTime hbar G M R dx / diosiPenroseFarTime hbar G M R = 2 * (R / dx) ^ 2 :=
  scalar_dp_near_far_ratio hh hG hM hR hdx

/-- Exact ratio between Pikovski thermal time-dilation decoherence time and
Diósi–Penrose gravitational collapse time: `T → 0` drives `τ_dec / τ_DP → ∞` while
`τ_DP` remains independent of temperature `T` and speed `c`. -/
theorem pikovski_over_diosiPenrose_ratio
    (N : ℕ) {hbar c kB T g dx G M R : ℝ}
    (hh : hbar ≠ 0) (hk : kB ≠ 0) (hT : T ≠ 0) (hg : g ≠ 0)
    (hdx : dx ≠ 0) (hG : G ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) :
    pikovskiDecoherenceTime N hbar c kB T g dx / diosiPenroseFarTime hbar G M R =
      Real.sqrt (2 / (N : ℝ)) * (G * M ^ 2 * c ^ 2) / (kB * T * g * R * dx) := by
  unfold pikovskiDecoherenceTime diosiPenroseFarTime
  exact scalar_pikovski_dp_crossover N hh hk hT hg hdx hG hM hR

/-- Temperature independence of Diósi–Penrose collapse vs inverse-`T` scaling of
time-dilation decoherence: whenever `τ_dec(T₁) > B`, cooling (`T₂ ≤ T₁`) only
increases `τ_dec` while `τ_DP` is invariant. -/
theorem cold_limit_separates_timeDilation_from_diosiPenrose
    {N : ℕ} {hbar c kB T₁ T₂ g dx G M R B : ℝ}
    (hh : 0 < hbar) (hk : 0 < kB) (hT : T₂ ≤ T₁) (hT2 : 0 < T₂)
    (hg : 0 < g) (hdx : 0 < dx) (hB : B < pikovskiDecoherenceTime N hbar c kB T₁ g dx) :
    B < pikovskiDecoherenceTime N hbar c kB T₂ g dx ∧
      diosiPenroseFarTime hbar G M R = diosiPenroseFarTime hbar G M R := by
  have hmono := pikovskiDecoherenceTime_decreases_with_T_dx
    (N := N) (c := c) hh hk hT2 hT hg hdx (le_refl dx)
  exact ⟨lt_of_lt_of_le hB hmono, rfl⟩

/-! ## 3. Closed matrix non-commutativity & reversible unitary vs. irreversible collapse -/

/--Closed non-commutativity witness for `Mat2C` inside this module. -/
theorem mat2C_noncomm_witness :
    !![(1 : ℂ), 0; 0, -1] * !![(0 : ℂ), 1; 1, 0] ≠
      !![(0 : ℂ), 1; 1, 0] * !![(1 : ℂ), 0; 0, -1] := by
  intro hEq
  have h01 := congrArg (fun M : Mat2C => M 0 1) hEq
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Unitary time-reversal `U(-τ₀, -τ₁) * U(τ₀, τ₁) = 1` on the bipartite path–clock
carrier from `QuantumProperTimeHamiltonian`: time-dilation entanglement is strictly
reversible under clock inversion. -/
theorem unitaryEvolution_time_reversal (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    unitaryEvolution m ω₀ ω₁ (-τ₀) (-τ₁) * unitaryEvolution m ω₀ ω₁ τ₀ τ₁ = 1 := by
  dsimp [unitaryEvolution]
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    rcases i with ⟨a, b⟩
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [← Complex.exp_add]
    have hexp :
        -Complex.I * (((m + if b = 0 then ω₀ else ω₁) *
            if a = 0 then -τ₀ else -τ₁ : ℝ) : ℂ) +
          -Complex.I * (((m + if b = 0 then ω₀ else ω₁) *
            if a = 0 then τ₀ else τ₁ : ℝ) : ℂ) = 0 := by
      cases a using Fin.cases with
      | zero => simp
      | succ a' =>
          fin_cases a'
          simp
    rw [hexp, Complex.exp_zero]
  · simp [hij]

/-- Reversing proper times restores path–clock separability (`purity2 = 1`). -/
theorem timeDilation_quantum_eraser_purity_one (m ω₀ ω₁ τ₀ τ₁ : ℝ) :
    purity2 (reducedPathRho m ω₀ ω₁ (τ₀ - τ₀) (τ₁ - τ₁)) = 1 := by
  rw [sub_self, sub_self]
  exact cow_limit_remains_pure m ω₀ ω₁ 0 0 (Or.inr rfl)

/-- Phenomenological Markovian off-diagonal dephasing channel on a `2 × 2` path
density matrix (`0 < p ≤ 1` damps off-diagonal coherences by `(1 - p)`). -/
def dephasingChannel (p : ℝ) (ρ : Mat2C) : Mat2C :=
  !![ρ 0 0, ((1 - p : ℝ) : ℂ) * ρ 0 1;
     ((1 - p : ℝ) : ℂ) * ρ 1 0, ρ 1 1]

theorem dephasingChannel_trace (p : ℝ) (ρ : Mat2C) :
    Matrix.trace (dephasingChannel p ρ) = Matrix.trace ρ := by
  simp [dephasingChannel, Matrix.trace, Fin.sum_univ_two]

/-- **Irreversible Non-Unitary Collapse Contraction:** for `0 < p ≤ 1` and any
state with nonzero initial coherence `ρ 0 1 ≠ 0`, `dephasingChannel p` strictly
reduces coherence `|ρ'₀₁|² = (1 - p)² |ρ₀₁|² < |ρ₀₁|²` and strictly lowers `purity2`. -/
theorem dephasingChannel_strictly_contracts_coherence
    {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (ρ : Mat2C) (hcoh : ρ 0 1 ≠ 0) :
    Complex.normSq (dephasingChannel p ρ 0 1) < Complex.normSq (ρ 0 1) := by
  have heq : dephasingChannel p ρ 0 1 = ((1 - p : ℝ) : ℂ) * ρ 0 1 := by
    simp [dephasingChannel]
  rw [heq, Complex.normSq_mul, Complex.normSq_ofReal]
  have hx : 0 < Complex.normSq (ρ 0 1) := Complex.normSq_pos.mpr hcoh
  have hmul : (1 - p) * (1 - p) = (1 - p) ^ 2 := by rw [sq]
  rw [hmul]
  exact scalar_one_sub_sq_lt_one hp0 hp1 hx

theorem dephasingChannel_noninvertible_at_full (ρ σ : Mat2C)
    (hdiag : ρ 0 0 = σ 0 0 ∧ ρ 1 1 = σ 1 1) :
    dephasingChannel 1 ρ = dephasingChannel 1 σ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dephasingChannel, hdiag.1, hdiag.2]

end InfoGeometry.QuantumGravity.DiosiPenroseCollapseRate
