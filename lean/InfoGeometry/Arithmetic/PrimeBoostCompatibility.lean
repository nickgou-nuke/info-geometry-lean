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
  InfoGeometry.Algebra.ShearMonodromy.A.map (Int.castRingHom ℝ)

/-- The two existing shear roots are exactly the native relative spectrum
with the identity reference metric. -/
theorem mem_realShearMatrix_relativeSpectrum_iff (μ : ℝ) :
    μ ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ↔
      μ = larger ∨ μ = smaller := by
  simp only [relativeSpectrum, relativeOperator, inv_one, Units.val_one, one_mul]
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  change realShearMatrix.charpoly.eval μ = 0 ↔ μ = larger ∨ μ = smaller
  rw [realShearMatrix, Matrix.charpoly_map, real_charpoly_eval]
  simp only [mul_eq_zero, sub_eq_zero]

/-- The shear target used by prime transport is a normalization of the two
actual roots of the full shear matrix, rather than a new probability convention. -/
theorem shear_probability_spectral_normalization :
    larger ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ∧
      smaller ∈ relativeSpectrum (1 : (Matrix (Fin 2) (Fin 2) ℝ)ˣ) realShearMatrix ∧
      probability = larger / (larger + smaller) := by
  refine ⟨(mem_realShearMatrix_relativeSpectrum_iff larger).2 (Or.inl rfl),
    (mem_realShearMatrix_relativeSpectrum_iff smaller).2 (Or.inr rfl), ?_⟩
  rw [roots_sum]
  rfl


theorem primeMass_mem_Ioo (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight r β n) ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [odd_mass r hr hβ]
  exact ⟨logistic_pos _, logistic_lt_one _⟩

theorem logit_primeMass (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    logOdds (∑' n, oddWeight r β n) = -β * Real.log (r : ℝ) := by
  rw [odd_mass r hr hβ]
  exact logOdds_logistic _

/-- The prime marginal is the binary Gibbs weight with energy `log r`. -/
theorem primeMass_eq_one_div (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    (∑' n, oddWeight r β n) = 1 / (1 + (r : ℝ) ^ β) := by
  rw [odd_mass r hr hβ]
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast r.pos
  have hp : (r : ℝ) ^ β = Real.exp (β * Real.log (r : ℝ)) := by
    rw [Real.rpow_def_of_pos hr0]
    congr 1
    ring
  change Real.exp (-β * Real.log (r : ℝ)) /
    (1 + Real.exp (-β * Real.log (r : ℝ))) = 1 / (1 + (r : ℝ) ^ β)
  rw [hp, show -β * Real.log (r : ℝ) = -(β * Real.log (r : ℝ)) by ring,
    Real.exp_neg]
  have he : Real.exp (β * Real.log (r : ℝ)) ≠ 0 := Real.exp_ne_zero _
  have hd : 1 + Real.exp (β * Real.log (r : ℝ)) ≠ 0 := by positivity
  field_simp [he, hd] <;> ring

/-- The mass at a fixed prime identifies the admissible inverse temperature. -/
theorem primeMass_eq_iff (r : ℕ+) (hr : Nat.Prime r)
    {β γ : ℝ} (hβ : 1 < β) (hγ : 1 < γ) :
    (∑' n, oddWeight r β n) = (∑' n, oddWeight r γ n) ↔ β = γ := by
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
    transport s (∑' n, oddWeight r β n) = (∑' n, oddWeight r γ n) ↔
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
    transport (temperatureRapidity r β γ) (∑' n, oddWeight r β n) =
      (∑' n, oddWeight r γ n) :=
  (transport_primeMass_iff _ r hr hβ hγ).2 rfl

/-- The transported arithmetic probability is the normalized first diagonal
entry of the existing real matrix exponential boost. -/
theorem transported_primeMass_as_boost (s : ℝ) (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport s (∑' n, oddWeight r β n) =
      exp ((s - β * Real.log (r : ℝ) / 2) • sigmaZ) 0 0 /
        (exp ((s - β * Real.log (r : ℝ) / 2) • sigmaZ)).trace := by
  rw [transport_eq_logistic s _ (primeMass_mem_Ioo r hr hβ),
    logit_primeMass r hr hβ,
    InfoGeometry.Clifford.PhaseBoostPrimeParity.normalized_boost]
  change logistic (-β * Real.log (r : ℝ) + 2 * s) =
    logistic (2 * (s - β * Real.log (r : ℝ) / 2))
  congr 1
  ring

/-- The unique boost from the prime marginal to the normalized larger shear
root `(3 + sqrt 5)/6`. This scalar is a normalized spectral weight. -/
def shearRapidity (r : ℕ+) (β : ℝ) : ℝ :=
  Real.log InfoGeometry.Algebra.ShearMonodromy.larger +
    β * Real.log (r : ℝ) / 2

theorem transport_primeMass_to_shear_iff (s : ℝ) (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport s (∑' n, oddWeight r β n) =
        InfoGeometry.Algebra.ShearMonodromy.probability ↔
      s = shearRapidity r β := by
  rw [transport_eq_iff s _ _ (primeMass_mem_Ioo r hr hβ)
      InfoGeometry.Algebra.ShearMonodromy.probability_mem,
    logit_primeMass r hr hβ]
  have hs : logOdds InfoGeometry.Algebra.ShearMonodromy.probability =
      2 * Real.log InfoGeometry.Algebra.ShearMonodromy.larger :=
    InfoGeometry.Algebra.ShearMonodromy.spectral_logit
  rw [hs]
  have he : (2 * Real.log InfoGeometry.Algebra.ShearMonodromy.larger -
        -β * Real.log (r : ℝ)) / 2 = shearRapidity r β := by
    unfold shearRapidity
    ring
  rw [he]

theorem transport_primeMass_to_shear (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) :
    transport (shearRapidity r β) (∑' n, oddWeight r β n) =
      InfoGeometry.Algebra.ShearMonodromy.probability :=
  (transport_primeMass_to_shear_iff _ r hr hβ).2 rfl

/-- The prime-to-shear transport has strictly positive rapidity. -/
theorem shearRapidity_pos (r : ℕ+) (hr : Nat.Prime r)
    {β : ℝ} (hβ : 1 < β) : 0 < shearRapidity r β := by
  have hr1 : 1 < (r : ℝ) := by exact_mod_cast hr.one_lt
  have hl : 1 < InfoGeometry.Algebra.ShearMonodromy.larger := by
    unfold InfoGeometry.Algebra.ShearMonodromy.larger
    linarith [Real.sqrt_nonneg (5 : ℝ)]
  unfold shearRapidity
  exact add_pos (Real.log_pos hl)
    (div_pos (mul_pos (by linarith [hβ] : 0 < β) (Real.log_pos hr1)) (by norm_num))

end InfoGeometry.Arithmetic.PrimeBoostCompatibility
