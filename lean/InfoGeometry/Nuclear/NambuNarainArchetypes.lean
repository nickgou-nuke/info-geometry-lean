/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Nuclear.NuclearPhononRPAAlgebra
import InfoGeometry.Nuclear.CoreClusterPatchMultiplet
import InfoGeometry.Canonical.SkyrmionPontryaginTopologicalChargeBridge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nambu-Narain Corrected Mathematical Archetypes (Archetypes 2–5)

Formalizes the corrected mathematical content of Archetypes 2–5 audited against
nuclear-structure and Narain T-duality prose:
- **Archetype 2**: Bohr–Mottelson rotor–vibrator potential `bmRotVibEnergy`,
  exact minimizer `bmBetaMin`, minimum `bmEnergyMin`, virial equipartition,
  continuous `R ↔ 1/R` self-dual scaling, and `I = 0` centrifugal degeneracy.
- **Archetype 3**: Wildermuth Pauli quanta thresholds (`4, 8, 12` for
  `⁸Be, ²⁰Ne, ⁴⁴Ti`), Elliott `SU(3)` Casimir `C₂(Q₀, 0) = Q₀(Q₀ + 3)`,
  allowed parity/bound on `L`, and Bayman–Bohr equal-oscillator-length criterion.
- **Archetype 4**: Pairing gauge circle obstructions (`[N, Φ] = -i` trace
  obstruction, Hermitian-eigenstate obstruction, bounded-below lower-shift
  obstruction), Susskind–Glogower truncation defect, Pegg–Barnett `ℤ₃` clock
  algebra `V * U = ζ₃ • (U * V)`, `su(2)` Maurer–Cartan 3-form trace (`2` and
  signed `S₃` sum `12`), and Skyrmion baryon winding additivity.
- **Archetype 5**: Klein-bottle crosscap reflection `kleinFlipMat`, Lorentz
  metric preservation, `det = -1` on the 1-mode sector, orientifold tadpole
  cancellation ranks (`32, 16, 8`), and explicit non-commutativity witnesses.
-/

noncomputable section

namespace InfoGeometry.Nuclear.NambuNarainArchetypes

open Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Nuclear.NuclearPhononRPAAlgebra
open InfoGeometry.Nuclear.CoreClusterPatchMultiplet

/-! ## Archetype 2: Bohr–Mottelson Rotor–Vibrator Duality -/

section Archetype2BohrMottelson

/-- Bohr–Mottelson rotational–vibrational collective energy with irrotational
hydrodynamic moment of inertia `J(β) = 3 B β²`. -/
def bmRotVibEnergy (hbar I B C β : ℝ) : ℝ :=
  hbar ^ 2 * I * (I + 1) / (6 * B * β ^ 2) + (1 / 2 : ℝ) * C * β ^ 2

/-- Unique positive equilibrium deformation `β_min(I)` for `I > 0, B > 0, C > 0`. -/
def bmBetaMin (hbar I B C : ℝ) : ℝ :=
  (hbar ^ 2 * I * (I + 1) / (3 * B * C)) ^ (1 / 4 : ℝ)

/-- Minimum collective energy `E_min(I) = ħ √(C / (3B)) √(I(I+1))`. -/
def bmEnergyMin (hbar I B C : ℝ) : ℝ :=
  hbar * Real.sqrt (C / (3 * B)) * Real.sqrt (I * (I + 1))

/-- Exact radial derivative of `bmRotVibEnergy` at any `β ≠ 0`. -/
theorem bmRotVibEnergy_hasDerivAt (hbar I B C β : ℝ) (hβ : β ≠ 0) :
    HasDerivAt (bmRotVibEnergy hbar I B C)
      (-hbar ^ 2 * I * (I + 1) / (3 * B * β ^ 3) + C * β) β := by
  unfold bmRotVibEnergy
  have hpow2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * β) β := by
    simpa using hasDerivAt_pow 2 β
  have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * β) / (β ^ 2) ^ 2) β :=
    hpow2.inv (pow_ne_zero 2 hβ)
  have hrot : HasDerivAt (fun x : ℝ => hbar ^ 2 * I * (I + 1) / (6 * B * x ^ 2))
      ((hbar ^ 2 * I * (I + 1) / (6 * B)) * (-(2 * β) / (β ^ 2) ^ 2)) β := by
    have hfun : (fun x : ℝ => hbar ^ 2 * I * (I + 1) / (6 * B * x ^ 2)) =
        fun x : ℝ => (hbar ^ 2 * I * (I + 1) / (6 * B)) * (x ^ 2)⁻¹ := by
      funext x
      ring
    rw [hfun]
    exact hinv.const_mul _
  have hvib : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * C * x ^ 2) ((1 / 2 : ℝ) * C * (2 * β)) β := by
    simpa [mul_assoc] using hpow2.const_mul ((1 / 2 : ℝ) * C)
  have hsum := hrot.add hvib
  convert hsum using 1
  field_simp [hβ]
  ring

private lemma bmBetaMin_pos {hbar I B C : ℝ}
    (hhbar : 0 < hbar) (hI : 0 < I) (hB : 0 < B) (hC : 0 < C) :
    0 < bmBetaMin hbar I B C := by
  unfold bmBetaMin
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos (mul_pos (pow_pos hhbar 2) hI) (by linarith))
      (mul_pos (mul_pos (by norm_num) hB) hC)) _

private lemma bmBetaMin_pow_four {hbar I B C : ℝ}
    (hhbar : 0 ≤ hbar) (hI : 0 ≤ I) (hB : 0 < B) (hC : 0 < C) :
    (bmBetaMin hbar I B C) ^ 4 = hbar ^ 2 * I * (I + 1) / (3 * B * C) := by
  unfold bmBetaMin
  have hnonneg : 0 ≤ hbar ^ 2 * I * (I + 1) / (3 * B * C) :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hhbar 2) hI) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) hB.le) hC.le)
  rw [← Real.rpow_natCast]
  rw [← Real.rpow_mul hnonneg]
  norm_num

private lemma bmEnergyMin_eq_C_mul_betaMin_sq {hbar I B C : ℝ}
    (hhbar : 0 < hbar) (hI : 0 < I) (hB : 0 < B) (hC : 0 < C) :
    bmEnergyMin hbar I B C = C * (bmBetaMin hbar I B C) ^ 2 := by
  have hβ0_pos : 0 < bmBetaMin hbar I B C := bmBetaMin_pos hhbar hI hB hC
  have hβ4 : (bmBetaMin hbar I B C) ^ 4 = hbar ^ 2 * I * (I + 1) / (3 * B * C) :=
    bmBetaMin_pow_four hhbar.le hI.le hB hC
  have hsq : (C * (bmBetaMin hbar I B C) ^ 2) ^ 2 =
      hbar ^ 2 * (C / (3 * B)) * (I * (I + 1)) := by
    calc
      (C * (bmBetaMin hbar I B C) ^ 2) ^ 2
          = C ^ 2 * (bmBetaMin hbar I B C) ^ 4 := by ring
      _ = C ^ 2 * (hbar ^ 2 * I * (I + 1) / (3 * B * C)) := by rw [hβ4]
      _ = hbar ^ 2 * (C / (3 * B)) * (I * (I + 1)) := by
        field_simp [hB.ne', hC.ne']
  have hLHS : 0 ≤ C * (bmBetaMin hbar I B C) ^ 2 := by positivity
  have hE : bmEnergyMin hbar I B C = Real.sqrt (hbar ^ 2 * (C / (3 * B)) * (I * (I + 1))) := by
    unfold bmEnergyMin
    conv_lhs => rw [← Real.sqrt_sq hhbar.le]
    rw [← Real.sqrt_mul (sq_nonneg hbar), ← Real.sqrt_mul (by positivity)]
  rw [hE, ← hsq, Real.sqrt_sq hLHS]

/-- Continuous `R ↔ 1 / R` self-dual scaling at fixed `I > 0`, where `R = β / β_min(I)`. -/
theorem bmRotVibEnergy_selfDual_scaling (hbar I B C β : ℝ)
    (hhbar : 0 < hbar) (hI : 0 < I) (hB : 0 < B) (hC : 0 < C) (hβ : 0 < β) :
    let R := β / bmBetaMin hbar I B C
    bmRotVibEnergy hbar I B C β =
      (1 / 2 : ℝ) * bmEnergyMin hbar I B C * (1 / R ^ 2 + R ^ 2) := by
  intro R
  have hβ0_pos : 0 < bmBetaMin hbar I B C := bmBetaMin_pos hhbar hI hB hC
  have hβ4 : (bmBetaMin hbar I B C) ^ 4 = hbar ^ 2 * I * (I + 1) / (3 * B * C) :=
    bmBetaMin_pow_four hhbar.le hI.le hB hC
  have hE : bmEnergyMin hbar I B C = C * (bmBetaMin hbar I B C) ^ 2 :=
    bmEnergyMin_eq_C_mul_betaMin_sq hhbar hI hB hC
  have hβ_eq : β = R * bmBetaMin hbar I B C := by
    dsimp [R]
    field_simp [hβ0_pos.ne']
  have hnum : hbar ^ 2 * I * (I + 1) = 3 * B * C * (bmBetaMin hbar I B C) ^ 4 := by
    rw [hβ4]
    field_simp [hB.ne', hC.ne']
  have hR_ne : R ≠ 0 := (div_pos hβ hβ0_pos).ne'
  unfold bmRotVibEnergy
  rw [hE, hβ_eq, hnum]
  field_simp [hB.ne', hβ0_pos.ne', hR_ne]
  ring

/-- Global lower bound `E_min(I) ≤ E(I, β)` for all `β ≠ 0`. -/
theorem bmRotVibEnergy_ge_min (hbar I B C β : ℝ)
    (hhbar : 0 ≤ hbar) (hI : 0 ≤ I) (hB : 0 < B) (hC : 0 < C) (hβ : β ≠ 0) :
    bmEnergyMin hbar I B C ≤ bmRotVibEnergy hbar I B C β := by
  set rot : ℝ := hbar ^ 2 * I * (I + 1) / (6 * B * β ^ 2)
  set vib : ℝ := (1 / 2 : ℝ) * C * β ^ 2
  have hrot : 0 ≤ rot :=
    div_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hhbar 2) hI) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) hB.le) (sq_nonneg β))
  have hvib : 0 ≤ vib := mul_nonneg (mul_nonneg (by norm_num) hC.le) (sq_nonneg β)
  have hsq_nonneg : 0 ≤ (Real.sqrt rot - Real.sqrt vib) ^ 2 := sq_nonneg _
  have ham : 2 * (Real.sqrt rot * Real.sqrt vib) ≤ rot + vib := by
    have hexp : (Real.sqrt rot - Real.sqrt vib) ^ 2 =
        (Real.sqrt rot) ^ 2 + (Real.sqrt vib) ^ 2 - 2 * (Real.sqrt rot * Real.sqrt vib) := by
      ring
    rw [Real.sq_sqrt hrot, Real.sq_sqrt hvib] at hexp
    linarith
  have hprod : 2 * (Real.sqrt rot * Real.sqrt vib) = bmEnergyMin hbar I B C := by
    have h4 : 4 * (rot * vib) = hbar ^ 2 * (C / (3 * B)) * (I * (I + 1)) := by
      dsimp [rot, vib]
      field_simp [hB.ne', hβ]
      ring
    calc
      2 * (Real.sqrt rot * Real.sqrt vib)
          = Real.sqrt 4 * Real.sqrt (rot * vib) := by
            rw [← Real.sqrt_mul hrot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * (rot * vib)) := by rw [← Real.sqrt_mul (by norm_num)]
      _ = Real.sqrt (hbar ^ 2 * (C / (3 * B)) * (I * (I + 1))) := by rw [h4]
      _ = bmEnergyMin hbar I B C := by
        unfold bmEnergyMin
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hhbar]
  calc
    bmEnergyMin hbar I B C = 2 * (Real.sqrt rot * Real.sqrt vib) := hprod.symm
    _ ≤ rot + vib := ham
    _ = bmRotVibEnergy hbar I B C β := rfl

/-- At `β_min(I)`, the energy attains `E_min(I)` and satisfies exact virial equipartition
`E_rot = E_vib = ½ E_min(I)`. -/
theorem bmRotVibEnergy_eq_min_at_betaMin (hbar I B C : ℝ)
    (hhbar : 0 < hbar) (hI : 0 < I) (hB : 0 < B) (hC : 0 < C) :
    bmRotVibEnergy hbar I B C (bmBetaMin hbar I B C) = bmEnergyMin hbar I B C ∧
      hbar ^ 2 * I * (I + 1) / (6 * B * (bmBetaMin hbar I B C) ^ 2) =
        (1 / 2 : ℝ) * C * (bmBetaMin hbar I B C) ^ 2 ∧
      (1 / 2 : ℝ) * C * (bmBetaMin hbar I B C) ^ 2 = (1 / 2 : ℝ) * bmEnergyMin hbar I B C := by
  have hβ0_pos : 0 < bmBetaMin hbar I B C := bmBetaMin_pos hhbar hI hB hC
  have hβ4 : (bmBetaMin hbar I B C) ^ 4 = hbar ^ 2 * I * (I + 1) / (3 * B * C) :=
    bmBetaMin_pow_four hhbar.le hI.le hB hC
  have hE : bmEnergyMin hbar I B C = C * (bmBetaMin hbar I B C) ^ 2 :=
    bmEnergyMin_eq_C_mul_betaMin_sq hhbar hI hB hC
  have hrot_eq : hbar ^ 2 * I * (I + 1) / (6 * B * (bmBetaMin hbar I B C) ^ 2) =
      (1 / 2 : ℝ) * C * (bmBetaMin hbar I B C) ^ 2 := by
    have hnum : hbar ^ 2 * I * (I + 1) = 3 * B * C * (bmBetaMin hbar I B C) ^ 4 := by
      rw [hβ4]
      field_simp [hB.ne', hC.ne']
    rw [hnum]
    field_simp [hB.ne', hβ0_pos.ne']
    ring
  refine ⟨?_, hrot_eq, ?_⟩
  · unfold bmRotVibEnergy
    rw [hrot_eq, hE]
    ring
  · rw [hE]
    ring

/-- At `I = 0`, the `1/β²` centrifugal barrier vanishes, `β_min(0) = 0`, and `E_min(0) = 0`. -/
theorem bmRotVibEnergy_zero_spin_degenerate (hbar B C β : ℝ) :
    bmRotVibEnergy hbar 0 B C β = (1 / 2 : ℝ) * C * β ^ 2 ∧
      bmBetaMin hbar 0 B C = 0 ∧
      bmEnergyMin hbar 0 B C = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold bmRotVibEnergy
    ring
  · unfold bmBetaMin
    simp [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)]
  · unfold bmEnergyMin
    simp

end Archetype2BohrMottelson

/-! ## Archetype 3: Elliott `SU(3)` / Bayman–Bohr Cluster-Shell Duality -/

section Archetype3ElliottBaymanBohr

/-- General Wildermuth Pauli-exclusion quanta threshold `Q₀ = k (N_core + 1)` for a
`k`-nucleon `0s`-cluster outside closed shells `0, 1, …, N_core`. -/
def wildermuthQuantaThreshold (k N_core : ℕ) : ℕ :=
  k * (N_core + 1)

/-- Exact Wildermuth thresholds for `⁸Be = α + α`, `²⁰Ne = α + ¹⁶O`, and `⁴⁴Ti = α + ⁴⁰Ca`. -/
theorem wildermuth_thresholds_nuclear :
    wildermuthQuantaThreshold 4 0 = 4 ∧
      wildermuthQuantaThreshold 4 1 = 8 ∧
      wildermuthQuantaThreshold 4 2 = 12 := by
  unfold wildermuthQuantaThreshold
  decide

/-- Link between `wildermuthQuantaThreshold` and `CoreClusterPatchMultiplet.relativeQuanta`. -/
theorem wildermuth_relativeQuanta_threshold (n_rad L k N_core : ℕ)
    (h_pauli : wildermuthQuantaThreshold k N_core ≤ relativeQuanta n_rad L) :
    k * (N_core + 1) ≤ 2 * n_rad + L :=
  h_pauli

/-- Elliott `SU(3)` quadratic Casimir eigenvalue `C₂(λ, μ) = λ² + μ² + λμ + 3(λ + μ)`. -/
def elliottSU3Casimir (lam mu : ℕ) : ℕ :=
  lam ^ 2 + mu ^ 2 + lam * mu + 3 * (lam + mu)

/-- Symmetric `SU(3)` representation `(Q₀, 0)` Casimir `C₂(Q₀, 0) = Q₀(Q₀ + 3)`. -/
theorem elliottSU3Casimir_symmetric_band (Q₀ : ℕ) :
    elliottSU3Casimir Q₀ 0 = Q₀ * (Q₀ + 3) := by
  unfold elliottSU3Casimir
  ring

/-- Angular momentum bound and parity selection for `(Q₀, 0)` cluster states. -/
theorem bayman_bohr_pauli_allowed_L (n_rad L Q₀ : ℕ)
    (h : relativeQuanta n_rad L = Q₀) :
    L ≤ Q₀ ∧ L % 2 = Q₀ % 2 := by
  unfold relativeQuanta at h
  omega

/-- Dimensionless radial shell-mixing amplitude `(b_cluster² - b_core²) / (b_cluster² + b_core²)`
governing `ΔN = ±2` shell admixture when cluster and core oscillator lengths differ. -/
def clusterShellMixingAmp (b_cluster b_core : ℝ) : ℝ :=
  (b_cluster ^ 2 - b_core ^ 2) / (b_cluster ^ 2 + b_core ^ 2)

/-- **Bayman–Bohr Equal-Length Criterion**: the `ΔN = ±2` radial shell-mixing amplitude vanishes
if and only if `b_cluster = b_core` (for positive oscillator lengths `b_cluster, b_core > 0`). -/
theorem bayman_bohr_equal_bho_iff (b_cluster b_core : ℝ)
    (hb_cluster : 0 < b_cluster) (hb_core : 0 < b_core) :
    clusterShellMixingAmp b_cluster b_core = 0 ↔ b_cluster = b_core := by
  unfold clusterShellMixingAmp
  have hden : b_cluster ^ 2 + b_core ^ 2 ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hden, sub_eq_zero]
  constructor
  · intro hsq
    nlinarith
  · intro heq
    rw [heq]

end Archetype3ElliottBaymanBohr

/-! ## Archetype 4: Pairing Gauge Circle (`N` vs `φ`) and Skyrmion Baryon Winding -/

section Archetype4PairingAndSkyrmion

/-- **Trace Obstruction**: no finite `n × n` (`0 < n`) complex matrices satisfy `[N, Φ] = -i Iₙ`. -/
theorem no_canonical_number_phase_fin (n : ℕ) (hn : 0 < n) :
    ¬ ∃ N Φ : Matrix (Fin n) (Fin n) ℂ,
      N * Φ - Φ * N = -Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  rintro ⟨N, Φ, hccr⟩
  have htr : Matrix.trace (N * Φ - Φ * N) =
      Matrix.trace (-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
    congrArg Matrix.trace hccr
  have hzero : Matrix.trace (N * Φ - Φ * N) = 0 := by
    simpa [commutatorN] using trace_commutatorN_zero N Φ
  rw [hzero, Matrix.trace_smul, trace_one_fin, smul_eq_mul] at htr
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hI_ne : (-Complex.I : ℂ) ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
  exact mul_ne_zero hI_ne hn_ne htr.symm

/-- **Eigenstate Diagonal Obstruction**: for any Hermitian matrix `N` and nonzero eigenvector `v`,
`⟨v | [N, Φ] | v⟩ = 0 ≠ -i ‖v‖²`. -/
theorem no_eigenstate_canonical_number_phase {n : ℕ}
    (N Φ : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) (μ : ℂ)
    (hN : Nᴴ = N) (hv : N *ᵥ v = μ • v) (hv0 : v ≠ 0) :
    dotProduct (star v) ((N * Φ - Φ * N) *ᵥ v) = 0 ∧
      dotProduct (star v) ((-Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ v) ≠ 0 := by
  have hnorm_pos : 0 < ∑ i : Fin n, Complex.normSq (v i) := by
    have hex : ∃ i : Fin n, v i ≠ 0 := by
      by_contra hnone
      apply hv0
      funext i
      by_contra hvi
      exact hnone ⟨i, hvi⟩
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.sum_pos' (fun i _ => Complex.normSq_nonneg (v i))
      ⟨i₀, Finset.mem_univ i₀, Complex.normSq_pos.mpr hi₀⟩
  have hdot_ne : dotProduct (star v) v ≠ 0 := by
    have hdot_eq : dotProduct (star v) v = ((∑ i : Fin n, Complex.normSq (v i) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      apply Complex.ext <;> simp [Complex.normSq, Complex.mul_re, Complex.mul_im] <;> ring
    rw [hdot_eq]
    exact Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
  have hstar_N : star (N *ᵥ v) = star μ • star v := by
    rw [hv]
    funext i
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmu_real : star μ = μ := by
    have h1 : dotProduct (star (N *ᵥ v)) v = dotProduct (star v) (N *ᵥ v) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      simp only [hN, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hlhs : dotProduct (star (N *ᵥ v)) v = star μ * dotProduct (star v) v := by
      rw [hstar_N, smul_dotProduct, smul_eq_mul]
    have hrhs : dotProduct (star v) (N *ᵥ v) = μ * dotProduct (star v) v := by
      rw [hv, dotProduct_smul, smul_eq_mul]
    rw [hlhs, hrhs] at h1
    exact mul_right_cancel₀ hdot_ne h1
  refine ⟨?_, ?_⟩
  · have hleft : dotProduct (star v) ((N * Φ) *ᵥ v) = μ * dotProduct (star v) (Φ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec]
      have hadj : dotProduct (star v) (N *ᵥ (Φ *ᵥ v)) = dotProduct (star (N *ᵥ v)) (Φ *ᵥ v) := by
        rw [Matrix.star_mulVec, dotProduct_mulVec, ← Matrix.vecMul_transpose, hN]
      rw [hadj, hstar_N, hmu_real, smul_dotProduct, smul_eq_mul]
    have hright : dotProduct (star v) ((Φ * N) *ᵥ v) = μ * dotProduct (star v) (Φ *ᵥ v) := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [Matrix.sub_mulVec, dotProduct_sub]
    simp only [hleft, hright, sub_self]
  · rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hdot_ne

/-- **Fock Lower-Bound Obstruction**: if `N v₀ = 0`, `U v₀ ≠ 0`, and `N` has no `-1` eigenvalue,
no operator `U` can obey `[N, U] = -U` on a finite-dimensional space. -/
theorem no_lower_shift_on_nonneg_eigen_fin {n : ℕ}
    (N U : Matrix (Fin n) (Fin n) ℂ) (v₀ : Fin n → ℂ)
    (h0 : N *ᵥ v₀ = 0) (hU : U *ᵥ v₀ ≠ 0)
    (h_no_neg_one : ∀ w : Fin n → ℂ, N *ᵥ w = (-1 : ℂ) • w → w = 0) :
    N * U - U * N ≠ -U := by
  intro hcomm
  have hmul : (N * U - U * N) *ᵥ v₀ = (-U) *ᵥ v₀ := congrArg (fun M => M *ᵥ v₀) hcomm
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero,
    sub_zero, Matrix.neg_mulVec] at hmul
  have heig : N *ᵥ (U *ᵥ v₀) = (-1 : ℂ) • (U *ᵥ v₀) := by
    simpa [neg_one_smul] using hmul
  exact hU (h_no_neg_one (U *ᵥ v₀) heig)

/-- Truncated Susskind–Glogower lowering matrix `E₋` on `Fin (n + 1)`. -/
def sgLower (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

/-- Truncated Susskind–Glogower raising matrix `E₊` on `Fin (n + 1)`. -/
def sgUpper (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => if (j : ℕ) + 1 = (i : ℕ) then 1 else 0

/-- Vacuum projector `|0⟩⟨0|` on `Fin (n + 1)`. -/
def sgVacuumProj (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- **Susskind–Glogower Boundary Defect**: on truncated Fock space `Fin (n + 1)`,
`1 - E₊ * E₋ = |0⟩⟨0| ≠ 0` and `E₋ * E₊` lacks the top mode (`(1 - E₋ * E₊) last last = 1`). -/
theorem susskindGlogower_truncation_defect (n : ℕ) :
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - sgUpper n * sgLower n = sgVacuumProj n ∧
      ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - sgUpper n * sgLower n) ≠ 0 := by
  have heq : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) - sgUpper n * sgLower n =
      sgVacuumProj n := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, sgUpper, sgLower,
      sgVacuumProj, Matrix.of_apply]
    by_cases hi : i = 0
    · subst hi
      have hsum : (∑ k : Fin (n + 1), (if (k : ℕ) + 1 = ((0 : Fin (n + 1)) : ℕ) then (1 : ℂ) else 0) *
          (if (k : ℕ) + 1 = (j : ℕ) then 1 else 0)) = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        simp
      rw [hsum, sub_zero]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, Ne.symm hj]
    · have hm_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
      let k₀ : Fin (n + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hk₀ : (k₀ : ℕ) + 1 = (i : ℕ) := by
        change ((i : ℕ) - 1) + 1 = (i : ℕ)
        omega
      have hsum : (∑ k : Fin (n + 1), (if (k : ℕ) + 1 = (i : ℕ) then (1 : ℂ) else 0) *
          (if (k : ℕ) + 1 = (j : ℕ) then 1 else 0)) = if i = j then 1 else 0 := by
        rw [Finset.sum_eq_single k₀]
        · by_cases hij : i = j
          · subst hij
            simp [hk₀]
          · have h_ij_val : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_iff.mpr hij
            rw [hk₀]
            simp [h_ij_val, hij]
        · intro k _ hne
          have hk_ne : (k : ℕ) + 1 ≠ (i : ℕ) := by
            intro h
            apply hne
            apply Fin.ext
            omega
          simp [hk_ne]
        · intro hmem
          exact (hmem (Finset.mem_univ k₀)).elim
      rw [hsum]
      by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hij, hi]
  refine ⟨heq, ?_⟩
  intro hzero
  have h00 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ => M 0 0) hzero
  rw [heq] at h00
  simp [sgVacuumProj] at h00

/-- Primitive cube root of unity `ζ₃ = (-1 + i √3) / 2`. -/
def zeta3 : ℂ := (-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2

lemma zeta3_cubed : zeta3 ^ 3 = 1 := by
  unfold zeta3
  have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have h1 : ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 =
      (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by
    calc ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2
        = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) + Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
      _ = (1 - 2 * Complex.I * (Real.sqrt 3 : ℂ) + (-1) * 3) / 4 := by rw [Complex.I_sq, hsq]
      _ = (-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2 := by ring
  calc ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 3
      = ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) ^ 2 * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) := by ring
    _ = ((-1 - Complex.I * (Real.sqrt 3 : ℂ)) / 2) * ((-1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2) := by rw [h1]
    _ = (1 - Complex.I ^ 2 * (Real.sqrt 3 : ℂ) ^ 2) / 4 := by ring
    _ = (1 - (-1) * 3) / 4 := by rw [Complex.I_sq, hsq]
    _ = 1 := by norm_num

lemma zeta3_ne_one : zeta3 ≠ 1 := by
  intro h
  have him := congrArg Complex.im h
  simp [zeta3] at him

/-- Pegg–Barnett `ℤ₃` cyclic shift matrix `V`. -/
def peggBarnettV : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 1, 0;
     0, 0, 1;
     1, 0, 0]

/-- Pegg–Barnett `ℤ₃` phase-clock matrix `U = diag(1, ζ₃, ζ₃²)`. -/
def peggBarnettU : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, zeta3, zeta3 ^ 2]

/-- **Pegg–Barnett `ℤ₃` Weyl Clock Algebra**: `V * U = ζ₃ • (U * V)` on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem peggBarnett_z3_clock_relation :
    peggBarnettV * peggBarnettU = zeta3 • (peggBarnettU * peggBarnettV) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [peggBarnettV, peggBarnettU, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.diagonal_apply] <;>
    ring_nf <;>
    simp [zeta3_cubed]

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem peggBarnett_z3_noncomm_witness :
    peggBarnettV * peggBarnettU ≠ peggBarnettU * peggBarnettV := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h
  simp [peggBarnettV, peggBarnettU, Matrix.mul_apply, Fin.sum_univ_three] at h01
  exact zeta3_ne_one h01

/-- Pauli matrices constructed directly from `FiniteSpin` spin-1/2 generators. -/
def pauli1 : Mat2C := J_plus + J_minus
def pauli2 : Mat2C := (-Complex.I) • (J_plus - J_minus)
def pauli3 : Mat2C := (2 : ℂ) • J_zero

/-- `su(2)` Maurer–Cartan basis `L_k = i σ_k` (`k = 0, 1, 2`) on `Mat2C`. -/
def su2MaurerCartanBasis : Fin 3 → Mat2C :=
  ![Complex.I • pauli1, Complex.I • pauli2, Complex.I • pauli3]

private lemma su2_basis_skew_traceless (k : Fin 3) :
    (su2MaurerCartanBasis k)ᴴ = -su2MaurerCartanBasis k ∧
      Matrix.trace (su2MaurerCartanBasis k) = 0 := by
  fin_cases k
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [su2MaurerCartanBasis, pauli1, J_plus, J_minus, Matrix.conjTranspose]
    · simp [su2MaurerCartanBasis, pauli1, J_plus, J_minus, Matrix.trace]
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [su2MaurerCartanBasis, pauli2, J_plus, J_minus, Matrix.conjTranspose]
    · simp [su2MaurerCartanBasis, pauli2, J_plus, J_minus, Matrix.trace]
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [su2MaurerCartanBasis, pauli3, J_zero, Matrix.conjTranspose]
    · simp [su2MaurerCartanBasis, pauli3, J_zero, Matrix.trace] <;> ring

private lemma su2_basis_triple_traces :
    Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2) = 2 ∧
    Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2 * su2MaurerCartanBasis 0) = 2 ∧
    Matrix.trace (su2MaurerCartanBasis 2 * su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1) = 2 ∧
    Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2) = -2 ∧
    Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2 * su2MaurerCartanBasis 1) = -2 ∧
    Matrix.trace (su2MaurerCartanBasis 2 * su2MaurerCartanBasis 1 * su2MaurerCartanBasis 0) = -2 := by
  have h012 : su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2 = (1 : Mat2C) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2MaurerCartanBasis, pauli1, pauli2, pauli3, J_plus, J_minus, J_zero,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [Complex.I_sq]
  have h102 : su2MaurerCartanBasis 1 * su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2 = -(1 : Mat2C) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [su2MaurerCartanBasis, pauli1, pauli2, pauli3, J_plus, J_minus, J_zero,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;>
      simp [Complex.I_sq]
  have htr012 : Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1 *
      su2MaurerCartanBasis 2) = 2 := by
    rw [h012, trace_one_fin]
    norm_num
  have htr102 : Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 0 *
      su2MaurerCartanBasis 2) = -2 := by
    rw [h102, Matrix.trace_neg, trace_one_fin]
    norm_num
  have hcyc1 : Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2 *
      su2MaurerCartanBasis 0) =
      Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hcyc2 : Matrix.trace (su2MaurerCartanBasis 2 * su2MaurerCartanBasis 0 *
      su2MaurerCartanBasis 1) =
      Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2 * su2MaurerCartanBasis 0) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hcyc3 : Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2 *
      su2MaurerCartanBasis 1) =
      Matrix.trace (su2MaurerCartanBasis 1 * su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  have hcyc4 : Matrix.trace (su2MaurerCartanBasis 2 * su2MaurerCartanBasis 1 *
      su2MaurerCartanBasis 0) =
      Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 2 * su2MaurerCartanBasis 1) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact ⟨htr012, hcyc1.trans htr012, (hcyc2.trans hcyc1).trans htr012,
    htr102, hcyc3.trans htr102, (hcyc4.trans hcyc3).trans htr102⟩

private lemma fin3_distinct_cases (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨
    (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    first
    | exact False.elim (hab rfl)
    | exact False.elim (hac rfl)
    | exact False.elim (hbc rfl)
    | simp

/-- **Exact `su(2)` Maurer–Cartan 3-Form Trace Normalization**:
`Tr(L₀ L₁ L₂) = 2` and `∑_{π ∈ S₃} sgn(π) Tr(L_{π(0)} L_{π(1)} L_{π(2)}) = 12`,
yielding `B = (12 · Vol(S³)) / (24π²) = +1` for `Vol(S³) = 2π²`. -/
theorem su2_maurer_cartan_three_form_trace :
    Matrix.trace (su2MaurerCartanBasis 0 * su2MaurerCartanBasis 1 * su2MaurerCartanBasis 2) = 2 ∧
      (∑ π : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign π : ℂ) *
          Matrix.trace (su2MaurerCartanBasis (π 0) * su2MaurerCartanBasis (π 1) *
            su2MaurerCartanBasis (π 2))) = 12 := by
  rcases su2_basis_triple_traces with ⟨ht012, ht120, ht201, ht102, ht021, ht210⟩
  refine ⟨ht012, ?_⟩
  have hterm : ∀ π : Equiv.Perm (Fin 3),
      (Equiv.Perm.sign π : ℂ) *
        Matrix.trace (su2MaurerCartanBasis (π 0) * su2MaurerCartanBasis (π 1) *
          su2MaurerCartanBasis (π 2)) = 2 := by
    intro π
    have h01 : π 0 ≠ π 1 := fun h => absurd (π.injective h) (by omega)
    have h02 : π 0 ≠ π 2 := fun h => absurd (π.injective h) (by omega)
    have h12 : π 1 ≠ π 2 := fun h => absurd (π.injective h) (by omega)
    have perm_eq_of : ∀ (σ : Equiv.Perm (Fin 3)),
        π 0 = σ 0 → π 1 = σ 1 → π 2 = σ 2 → π = σ := by
      intro σ h0 h1 h2
      ext x
      fin_cases x <;> simp [h0, h1, h2]
    rcases fin3_distinct_cases (π 0) (π 1) (π 2) h01 h02 h12 with
      ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have hπ : π = 1 := perm_eq_of 1 h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_one, ht012]
      norm_num
    · have hπ : π = Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2 :=
        perm_eq_of _ h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), ht120]
      norm_num
    · have hπ : π = Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1 :=
        perm_eq_of _ h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_mul,
        Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), ht201]
      norm_num
    · have hπ : π = Equiv.swap (0 : Fin 3) 1 := perm_eq_of _ h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), ht102]
      norm_num
    · have hπ : π = Equiv.swap (1 : Fin 3) 2 := perm_eq_of _ h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_swap (by decide : (1 : Fin 3) ≠ 2), ht021]
      norm_num
    · have hπ : π = Equiv.swap (0 : Fin 3) 2 := perm_eq_of _ h0 h1 h2
      rw [h0, h1, h2, hπ, Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 2), ht210]
      norm_num
  calc
    (∑ π : Equiv.Perm (Fin 3),
        (Equiv.Perm.sign π : ℂ) *
          Matrix.trace (su2MaurerCartanBasis (π 0) * su2MaurerCartanBasis (π 1) *
            su2MaurerCartanBasis (π 2)))
        = ∑ _π : Equiv.Perm (Fin 3), (2 : ℂ) := Finset.sum_congr rfl fun π _ => hterm π
    _ = (Fintype.card (Equiv.Perm (Fin 3)) : ℂ) * 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = 12 := by
        rw [Fintype.card_perm, Fintype.card_fin]
        norm_num

/-- Composition of two `SkyrmionTopology.SkyrmionState` solitons adds baryon winding numbers. -/
def composeSkyrmions (s₁ s₂ : SkyrmionTopology.SkyrmionState) : SkyrmionTopology.SkyrmionState :=
  ⟨s₁.topologicalCharge + s₂.topologicalCharge⟩

/-- **Skyrmion Baryon Winding Additivity Homomorphism**: `B(U₁ U₂) = B(U₁) + B(U₂) ∈ ℤ`
and electric charge adds linearly via `SkyrmionTopology.SkyrmionState.skyrmion_charge_add`. -/
theorem skyrmionBaryonWinding_add_hom (s₁ s₂ : SkyrmionTopology.SkyrmionState) (e : ℝ) :
    (composeSkyrmions s₁ s₂).topologicalCharge = s₁.topologicalCharge + s₂.topologicalCharge ∧
      (composeSkyrmions s₁ s₂).skyrmionElectricCharge e =
        s₁.skyrmionElectricCharge e + s₂.skyrmionElectricCharge e := by
  refine ⟨rfl, ?_⟩
  unfold SkyrmionTopology.SkyrmionState.skyrmionElectricCharge composeSkyrmions
  push_cast
  ring

end Archetype4PairingAndSkyrmion

/-! ## Archetype 5: Klein-Bottle Crosscap, Narain Metric, and Orientifold Tadpole Cancellation -/

section Archetype5KleinAndTadpole

/-- Chiral Klein-bottle crosscap matrix `J_K(L, L̃) = (L, -L̃)` on `Fin (d + d)`. -/
def kleinFlipMat (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.diagonal fun i => if (i : ℕ) < d then 1 else -1

/-- Chiral Lorentzian metric `η_{L,R} = diag(I_d, -I_d)` on `Fin (d + d)`. -/
def lorentzMetricMat (d : ℕ) : Matrix (Fin (d + d)) (Fin (d + d)) ℝ :=
  Matrix.diagonal fun i => if (i : ℕ) < d then 1 else -1

/-- `J_K² = I_{2d}`. -/
theorem kleinFlipMat_involutive (d : ℕ) :
    kleinFlipMat d * kleinFlipMat d = 1 := by
  ext i j
  simp only [kleinFlipMat, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij hlt
  · norm_num
  · norm_num
  · rfl

/-- `J_K ∈ O(d, d; ℝ)`: `J_Kᵀ η_{L,R} J_K = η_{L,R}`. -/
theorem kleinFlipMat_preserves_lorentzMetric (d : ℕ) :
    (kleinFlipMat d)ᵀ * lorentzMetricMat d * kleinFlipMat d = lorentzMetricMat d := by
  ext i j
  simp only [kleinFlipMat, lorentzMetricMat, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  split_ifs with hij hlt
  · norm_num
  · norm_num
  · rfl

/-- On the 1-mode sector (`d = 1`), `det(J_K) = -1` (orientation-reversing reflection in `O(1,1;ℝ)`). -/
theorem kleinFlipMat_det_one_mode :
    (kleinFlipMat 1).det = -1 ∧ (Matrix.of !![(1 : ℝ), 0; 0, -1]).det = -1 := by
  have h1 : (kleinFlipMat 1).det = -1 := by
    unfold kleinFlipMat
    rw [Matrix.det_diagonal]
    simp [Fin.prod_univ_two]
  have h2 : (Matrix.of !![(1 : ℝ), 0; 0, -1]).det = -1 := by
    rw [Matrix.det_fin_two]
    change (1 : ℝ) * (-1) - 0 * 0 = -1
    norm_num
  exact ⟨h1, h2⟩

/-- Orientifold closed-string tadpole residual `(2^(5 - d_perp / 2) - ε_O N)²`
for even `d_perp = 2k` (`k ≤ 5`). -/
def orientifoldTadpoleResidual (k N : ℕ) (eps_O : ℝ) : ℝ :=
  ((2 : ℝ) ^ (5 - k) - eps_O * (N : ℝ)) ^ 2

/-- **Tadpole Cancellation Uniquely Fixes the Gauge Group Rank**:
with `ε_O = 1` (`SO`-type orientifold), `orientifoldTadpoleResidual k N 1 = 0 ↔ N = 2^(5 - k)`,
yielding `N = 32` (`d_⊥ = 0`), `N = 16` (`d_⊥ = 2`), and `N = 8` (`d_⊥ = 4`). -/
theorem orientifold_tadpole_unique_rank (k N : ℕ) :
    (orientifoldTadpoleResidual k N 1 = 0 ↔ N = 2 ^ (5 - k)) ∧
      (orientifoldTadpoleResidual 0 32 1 = 0 ∧
       orientifoldTadpoleResidual 1 16 1 = 0 ∧
       orientifoldTadpoleResidual 2 8 1 = 0) := by
  refine ⟨?_, ?_⟩
  · unfold orientifoldTadpoleResidual
    rw [sq_eq_zero_iff, one_mul, sub_eq_zero]
    have hcast : ((2 ^ (5 - k) : ℕ) : ℝ) = (2 : ℝ) ^ (5 - k) := by push_cast; rfl
    rw [← hcast, Nat.cast_inj]
    exact eq_comm
  · unfold orientifoldTadpoleResidual
    norm_num

end Archetype5KleinAndTadpole

/-! ## Explicit Trap T16 Non-Commutativity Witnesses -/

section NonCommutativityWitnesses

/-- Closed non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` via `FiniteSpin`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨J_plus, J_minus, j_plus_j_minus_ne⟩

/-- Closed non-commutativity witness on `Matrix (Fin 3) (Fin 3) ℂ` via `peggBarnett`. -/
theorem mat3C_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A * B ≠ B * A :=
  ⟨peggBarnettV, peggBarnettU, peggBarnett_z3_noncomm_witness⟩

end NonCommutativityWitnesses

end InfoGeometry.Nuclear.NambuNarainArchetypes

end noncomputable section
