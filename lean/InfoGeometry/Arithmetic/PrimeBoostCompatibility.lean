/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BoostLogitTransport
import InfoGeometry.Clifford.PhaseBoostPrimeParity
import InfoGeometry.Algebra.ShearMonodromy
import InfoGeometry.Geometry.MetricPencilSpectral

/-!
# Arithmetic inverse temperature under real boost transport

For a prime `r` and inverse temperature `β > 1`, the existing normalized
arithmetic distribution has odd-valuation mass `1 / (1 + r^β)`. Its logOdds
is `-β * log r`. The positive-cone action therefore transports this marginal
between temperatures by the unique rapidity `(β-γ) * log r / 2`.

The same action carries the prime marginal to the normalized larger root of
the unit shear characteristic polynomial. This identifies the scalar sample
parameters used by the existing ordered, operator-valued recovery theorem;
it does not recover operators from scalar probabilities alone.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.PrimeBoostCompatibility

open NormedSpace
open scoped Matrix.Norms.Operator
open InfoGeometry.Analysis.BipolarCrossRatioLog
open InfoGeometry.Analysis.BipolarCayleyOccupation
open InfoGeometry.Canonical.BoostLogitTransport
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Clifford.RealDiracMassExtensions
open InfoGeometry.Geometry.MetricPencilSpectral
open InfoGeometry.Algebra.ShearMonodromy

/-- The existing integral shear matrix, mapped entrywise into the real field.
This retains its full matrix action; no diagonal replacement is made. -/
def realShearMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  InfoGeometry.Algebra.ShearMonodromy.figEightA.map (Int.castRingHom ℝ)

private theorem realShearMatrix_charpoly_eval (μ : ℝ) :
    realShearMatrix.charpoly.eval μ = (μ - lambdaPlus) * (μ - lambdaMinus) := by
  have htr : realShearMatrix.trace = 3 := by
    simp [realShearMatrix, figEightA, Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hdet : realShearMatrix.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [realShearMatrix, figEightA]
  rw [Matrix.charpoly_fin_two, htr, hdet]
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  calc
    μ ^ 2 - 3 * μ + 1
        = μ ^ 2 - (lambdaPlus + lambdaMinus) * μ + lambdaPlus * lambdaMinus := by
      rw [lambdaPlus_add_lambdaMinus, lambdaPlus_mul_lambdaMinus]
    _ = (μ - lambdaPlus) * (μ - lambdaMinus) := by ring

/-- The two existing shear roots are exactly the native relative spectrum
with the identity reference metric. -/
theorem mem_realShearMatrix_relativeSpectrum_iff (μ : ℝ) :
    μ ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ↔
      μ = lambdaPlus ∨ μ = lambdaMinus := by
  simp only [relativeSpectrum, relativeOperator, inv_one, Units.val_one, one_mul]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  change realShearMatrix.charpoly.eval μ = 0 ↔ μ = lambdaPlus ∨ μ = lambdaMinus
  rw [realShearMatrix_charpoly_eval]
  simp only [mul_eq_zero, sub_eq_zero]

/-- The shear target used by prime transport is a normalization of the two
actual roots of the full shear matrix, rather than a new probability convention. -/
theorem shear_probability_spectral_normalization :
    lambdaPlus ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ∧
      lambdaMinus ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ∧
      lambdaPlus / 3 = lambdaPlus / (lambdaPlus + lambdaMinus) := by
  refine ⟨(mem_realShearMatrix_relativeSpectrum_iff lambdaPlus).2 (Or.inl rfl),
    (mem_realShearMatrix_relativeSpectrum_iff lambdaMinus).2 (Or.inr rfl), ?_⟩
  rw [lambdaPlus_add_lambdaMinus]

theorem primeMass_mem_Ioo (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    primeOddMass (r : ℕ) β ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [primeOddMass_eq_logistic hr hβ]
  exact ⟨InfoGeometry.Arithmetic.PrimeParityLogit.logistic_pos _,
    InfoGeometry.Arithmetic.PrimeParityLogit.logistic_lt_one _⟩

theorem logit_primeMass (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    logOdds (primeOddMass (r : ℕ) β) = -β * Real.log (r : ℝ) := by
  change InfoGeometry.Arithmetic.PrimeParityLogit.logit (primeOddMass (r : ℕ) β) =
    -β * Real.log (r : ℝ)
  exact InfoGeometry.Arithmetic.PrimeParityLogit.logit_primeOddMass hr hβ

/-- The prime marginal is the binary Gibbs weight with energy `log r`. -/
theorem primeMass_eq_one_div (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    primeOddMass (r : ℕ) β = 1 / (1 + (r : ℝ) ^ β) :=
  primeOddMass_eq hr hβ

/-- The factorization-indexed parity mass and the p-adic valuation mass are
the same normalized prime marginal. This connects the independent definitions
used by the two parity constructions under the summability hypothesis `β > 1`.
-/
theorem factorizationOddMass_eq_primeOddMass (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight r β n) = primeOddMass (r : ℕ) β := by
  rw [InfoGeometry.Arithmetic.PrimeParityLogit.odd_mass r hr hβ,
    InfoGeometry.Arithmetic.PrimeParityLogit.primeOddMass_eq_logistic
      (r := (r : ℕ)) hr hβ]

/-- The mass at a fixed prime identifies the admissible inverse temperature. -/
theorem primeMass_eq_iff (r : ℕ+) (hr : Nat.Prime r)
    {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    primeOddMass (r : ℕ) β = primeOddMass (r : ℕ) γ ↔ β = γ := by
  constructor
  · intro h
    have hh := congrArg logOdds h
    rw [logit_primeMass r hr hβ, logit_primeMass r hr hγ] at hh
    have hr1 : 1 < (r : ℝ) := by exact_mod_cast hr.one_lt
    have hlog : Real.log (r : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hr1)
    have he : β * Real.log (r : ℝ) = γ * Real.log (r : ℝ) := by linarith
    exact mul_right_cancel₀ hlog he
  · rintro rfl
    rfl

/-- The rapidity carrying inverse temperature `β` to inverse temperature `γ`.
Increasing rapidity increases odd mass, so decreases inverse temperature. -/
def temperatureRapidity (r : ℕ+) (β γ : ℝ) : ℝ :=
  (β - γ) * Real.log (r : ℝ) / 2

theorem temperatureRapidity_add (r : ℕ+) (β γ δ : ℝ) :
    temperatureRapidity r β γ + temperatureRapidity r γ δ =
      temperatureRapidity r β δ := by
  unfold temperatureRapidity
  ring

/-- The exact endpoint condition, including uniqueness of the rapidity. -/
theorem transport_primeMass_iff (s : ℝ) (r : ℕ+) (hr : Nat.Prime r)
    {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    transport s (primeOddMass (r : ℕ) β) = primeOddMass (r : ℕ) γ ↔
      s = temperatureRapidity r β γ := by
  rw [transport_eq_iff s _ _ (primeMass_mem_Ioo r hr hβ) (primeMass_mem_Ioo r hr hγ),
    logit_primeMass r hr hβ, logit_primeMass r hr hγ]
  have he : (-γ * Real.log (r : ℝ) - -β * Real.log (r : ℝ)) / 2 =
      temperatureRapidity r β γ := by
    unfold temperatureRapidity
    ring
  rw [he]

theorem transport_primeMass (r : ℕ+) (hr : Nat.Prime r)
    {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    transport (temperatureRapidity r β γ) (primeOddMass (r : ℕ) β) =
      primeOddMass (r : ℕ) γ :=
  (transport_primeMass_iff _ r hr hβ hγ).2 rfl

/-- The transported arithmetic probability is the normalized first diagonal
entry of the existing real matrix exponential boost. -/
theorem transported_primeMass_as_boost (s : ℝ) (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport s (primeOddMass (r : ℕ) β) =
      exp ((s - β * Real.log (r : ℝ) / 2) • sigmaZ) 0 0 /
        (exp ((s - β * Real.log (r : ℝ) / 2) • sigmaZ)).trace := by
  have hb := InfoGeometry.Clifford.PhaseBoostPrimeParity.boostState_00
    (s - β * Real.log (r : ℝ) / 2)
  rw [InfoGeometry.Clifford.PhaseBoostPrimeParity.boostState, Matrix.smul_apply,
    smul_eq_mul, ← div_eq_inv_mul] at hb
  rw [transport_eq_logistic s _ (primeMass_mem_Ioo r hr hβ),
    logit_primeMass r hr hβ]
  change InfoGeometry.Arithmetic.PrimeParityLogit.logistic (-β * Real.log (r : ℝ) + 2 * s) = _
  rw [show -β * Real.log (r : ℝ) + 2 * s = 2 * (s - β * Real.log (r : ℝ) / 2) by ring, ← hb]

/-- The unique boost from the prime marginal to the normalized larger shear
root `(3 + sqrt 5)/6`. This scalar is a normalized spectral weight. -/
def shearRapidity (r : ℕ+) (β : ℝ) : ℝ :=
  Real.log InfoGeometry.Algebra.ShearMonodromy.lambdaPlus +
    β * Real.log (r : ℝ) / 2

theorem shear_probability_mem :
    InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hp : 0 < InfoGeometry.Algebra.ShearMonodromy.lambdaPlus :=
    InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_pos
  have hm : 0 < InfoGeometry.Algebra.ShearMonodromy.lambdaMinus := by
    rw [InfoGeometry.Algebra.ShearMonodromy.lambdaMinus_eq_inv_lambdaPlus]
    exact inv_pos.mpr hp
  constructor
  · exact div_pos hp (by norm_num)
  · linarith [InfoGeometry.Algebra.ShearMonodromy.lambdaPlus_add_lambdaMinus]

theorem transport_primeMass_to_shear_iff (s : ℝ) (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport s (primeOddMass (r : ℕ) β) =
        InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 ↔
      s = shearRapidity r β := by
  rw [transport_eq_iff s _ _ (primeMass_mem_Ioo r hr hβ) shear_probability_mem,
    logit_primeMass r hr hβ]
  have hs : logOdds (InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3) =
      2 * Real.log InfoGeometry.Algebra.ShearMonodromy.lambdaPlus := by
    change InfoGeometry.Arithmetic.PrimeParityLogit.logit
      (InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3) = _
    exact InfoGeometry.Algebra.ShearMonodromy.spectral_logit
  rw [hs]
  have he : (2 * Real.log InfoGeometry.Algebra.ShearMonodromy.lambdaPlus -
        -β * Real.log (r : ℝ)) / 2 = shearRapidity r β := by
    unfold shearRapidity
    ring
  rw [he]

theorem transport_primeMass_to_shear (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport (shearRapidity r β) (primeOddMass (r : ℕ) β) =
      InfoGeometry.Algebra.ShearMonodromy.lambdaPlus / 3 :=
  (transport_primeMass_to_shear_iff _ r hr hβ).2 rfl

/-- The prime-to-shear transport has strictly positive rapidity. -/
theorem shearRapidity_pos (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) : 0 < shearRapidity r β := by
  have hr1 : 1 < (r : ℝ) := by exact_mod_cast hr.one_lt
  have hl : 1 < InfoGeometry.Algebra.ShearMonodromy.lambdaPlus := by
    unfold InfoGeometry.Algebra.ShearMonodromy.lambdaPlus
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  unfold shearRapidity
  exact add_pos (Real.log_pos hl)
    (div_pos (mul_pos (by linarith [hβ] : 0 < β) (Real.log_pos hr1)) (by norm_num))

end InfoGeometry.Arithmetic.PrimeBoostCompatibility
