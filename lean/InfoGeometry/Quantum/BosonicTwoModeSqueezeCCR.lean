/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Quantum.BosonicTwoModeSqueeze
import InfoGeometry.Physics.NuclearPhononRPAAlgebra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# CCR preservation for the two-mode squeeze

This module extends the finite sum/difference algebra with the repository's
bosonic RPA commutator carrier.  It proves the canonical commutator relation
for a hyperbolic two-mode transform.  It does not construct an infinite-mode
Fock implementer or infer a thermal state from the CCR alone.
-/

namespace InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR

set_option autoImplicit false

open InfoGeometry.Physics.NuclearPhononRPA

section CCR

variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The transformed annihilator mixes a mode with the other mode's creator. -/
def squeezedAnnihilator (rpa : PhononRPA ι A) (i j : ι) (u v : ℝ) : A :=
  u • rpa.Q i - v • rpa.Qdag j

/-- The algebraic creator-side partner.  The RPA carrier does not include a
`Star` structure, so this definition does not assert an adjoint identity. -/
def squeezedCreator (rpa : PhononRPA ι A) (i j : ι) (u v : ℝ) : A :=
  u • rpa.Qdag i - v • rpa.Q j

/-- Bilinearity of the associative commutator under the paired scalar
Bogoliubov transform. This reusable expansion is independent of the chosen
operator carrier. -/
theorem comm_smul_sub_smul
    (x y z w : A) (u v : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (u • x - v • y) (u • z - v • w) =
      (u ^ 2) • InfoGeometry.Physics.NuclearPhononRPA.comm x z -
        (u * v) • InfoGeometry.Physics.NuclearPhononRPA.comm x w -
        (v * u) • InfoGeometry.Physics.NuclearPhononRPA.comm y z +
        (v ^ 2) • InfoGeometry.Physics.NuclearPhononRPA.comm y w := by
  dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]
  simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm,
    smul_smul, pow_two]
  module

/-- The two-mode bosonic squeeze preserves the canonical annihilator/creator
commutator when its coefficients satisfy the hyperbolic normalization
`u² - v² = 1`.  This is an algebraic CCR theorem, not a Fock-space or KMS
claim. -/
theorem squeezed_CCR
    (rpa : PhononRPA ι A) (i j : ι) (u v : ℝ)
    (hnorm : u ^ 2 - v ^ 2 = 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm (squeezedAnnihilator rpa i j u v)
      (squeezedCreator rpa i j u v) = 1 := by
  rw [squeezedAnnihilator, squeezedCreator, comm_smul_sub_smul]
  have hself : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q i) (rpa.Qdag i) = 1 := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_Q_Qdag i i
  have hcross : InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q i) (rpa.Q j) = 0 := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_Q_Q i j
  have hcross' : InfoGeometry.Physics.NuclearPhononRPA.comm
      (rpa.Qdag j) (rpa.Qdag i) = 0 := by
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using rpa.comm_Qdag_Qdag j i
  have hreverse : InfoGeometry.Physics.NuclearPhononRPA.comm
      (rpa.Qdag j) (rpa.Q j) = -1 := by
    have h := rpa.comm_Q_Qdag j j
    have h' : rpa.Q j * rpa.Qdag j - rpa.Qdag j * rpa.Q j = 1 := by
      simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using h
    dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm]
    calc
      rpa.Qdag j * rpa.Q j - rpa.Q j * rpa.Qdag j =
          -(rpa.Q j * rpa.Qdag j - rpa.Qdag j * rpa.Q j) := by abel
      _ = -1 := by rw [h']
  rw [hself, hcross, hcross', hreverse]
  simp only [smul_zero, sub_zero, smul_neg]
  have hcast := congrArg (algebraMap ℝ A) hnorm
  have hcast' : algebraMap ℝ A (u ^ 2) - algebraMap ℝ A (v ^ 2) = 1 := by
    simpa using hcast
  calc
    u ^ 2 • (1 : A) + -(v ^ 2 • (1 : A)) =
        algebraMap ℝ A (u ^ 2) - algebraMap ℝ A (v ^ 2) := by
          simp only [Algebra.smul_def, map_pow, mul_one]
          noncomm_ring
    _ = 1 := hcast'

/-- The dimensionless pair-creation amplitude associated with positive inverse
temperature and positive mode frequency. This is only the scalar coefficient
used by the algebraic Bogoliubov transform below; it does not construct a
thermal state. -/
noncomputable def thermalPairCreationAmplitude (beta omega : ℝ) : ℝ :=
  Real.exp (-(beta * omega) / 2)

/-- The real rapidity whose hyperbolic tangent is the dimensionless thermal
pair-creation amplitude. -/
noncomputable def thermalSqueezeRapidity (beta omega : ℝ) : ℝ :=
  Real.artanh (thermalPairCreationAmplitude beta omega)

/-- At positive inverse temperature and positive frequency, the thermal
pair-creation amplitude lies strictly between zero and one. -/
theorem thermalPairCreationAmplitude_mem_unitInterval
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    0 < thermalPairCreationAmplitude beta omega ∧
      thermalPairCreationAmplitude beta omega < 1 := by
  have hproduct : 0 < beta * omega := mul_pos hbeta homega
  have hdiv : 0 < (beta * omega) / 2 := div_pos hproduct (by norm_num)
  have hexponent : -(beta * omega) / 2 < 0 := by linarith
  constructor
  · exact Real.exp_pos _
  · rw [thermalPairCreationAmplitude, Real.exp_lt_one_iff]
    exact hexponent

/-- Squaring the thermal pair-creation amplitude gives the Boltzmann ratio
for one oscillator quantum. -/
theorem thermalPairCreationAmplitude_sq_eq_boltzmann
    (beta omega : ℝ) :
    (thermalPairCreationAmplitude beta omega) ^ 2 =
      Real.exp (-(beta * omega)) := by
  rw [thermalPairCreationAmplitude, pow_two, ← Real.exp_add]
  congr 1
  ring

/-- The thermal rapidity is well-defined and has the prescribed Boltzmann
amplitude as its hyperbolic tangent. -/
theorem tanh_thermalSqueezeRapidity
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    Real.tanh (thermalSqueezeRapidity beta omega) =
      thermalPairCreationAmplitude beta omega := by
  apply Real.tanh_artanh
  have h := thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
  exact ⟨by linarith [h.1], h.2⟩

/-- Exact scalar occupation and pair-amplitude identities for the thermal
rapidity. These are hyperbolic-function identities for the Bogoliubov
coefficients; interpreting them as expectations requires a separately
constructed state. -/
theorem thermalRapidity_hyperbolic_moments
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    (Real.sinh (thermalSqueezeRapidity beta omega)) ^ 2 =
        (thermalPairCreationAmplitude beta omega) ^ 2 /
          (1 - (thermalPairCreationAmplitude beta omega) ^ 2) ∧
      Real.sinh (thermalSqueezeRapidity beta omega) *
          Real.cosh (thermalSqueezeRapidity beta omega) =
        thermalPairCreationAmplitude beta omega /
          (1 - (thermalPairCreationAmplitude beta omega) ^ 2) := by
  let q := thermalPairCreationAmplitude beta omega
  let r := thermalSqueezeRapidity beta omega
  have hq : q ∈ Set.Ioo (-1) 1 := by
    have h := thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
    exact ⟨by dsimp [q]; linarith [h.1], by dsimp [q]; exact h.2⟩
  have htanh : Real.tanh r = q := by
    dsimp [r, q]
    exact tanh_thermalSqueezeRapidity beta omega hbeta homega
  have hquot : Real.sinh r / Real.cosh r = q := by
    rw [← Real.tanh_eq_sinh_div_cosh]
    exact htanh
  have hcosh : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hsinh : Real.sinh r = q * Real.cosh r := by
    rw [div_eq_iff hcosh] at hquot
    nlinarith [hquot]
  have hnorm := Real.cosh_sq_sub_sinh_sq r
  have hq_sq_lt : q ^ 2 < 1 := by
    have hq_upper := hq.2
    have hq_lower := hq.1
    nlinarith
  have hden : 1 - q ^ 2 ≠ 0 := by linarith
  have hsinh_sq := congrArg (fun x : ℝ => x ^ 2) hsinh
  have hnumber : (Real.sinh r) ^ 2 * (1 - q ^ 2) = q ^ 2 := by
    nlinarith [hsinh_sq, hnorm]
  have hcosh_scaled : (Real.cosh r) ^ 2 * (1 - q ^ 2) = 1 := by
    nlinarith [hsinh_sq, hnorm]
  have hpair : (Real.sinh r * Real.cosh r) * (1 - q ^ 2) = q := by
    calc
      (Real.sinh r * Real.cosh r) * (1 - q ^ 2) =
          q * ((Real.cosh r) ^ 2 * (1 - q ^ 2)) := by rw [hsinh]; ring
      _ = q := by rw [hcosh_scaled]; ring
  constructor
  · change (Real.sinh r) ^ 2 = q ^ 2 / (1 - q ^ 2)
    field_simp [hden]
    exact hnumber
  · change Real.sinh r * Real.cosh r = q / (1 - q ^ 2)
    field_simp [hden]
    exact hpair

/-- The Bose--Einstein occupation factor for a positive inverse temperature
and mode frequency. This scalar definition is not a density matrix or a state
on the RPA algebra. -/
noncomputable def planckOccupationFactor (beta omega : ℝ) : ℝ :=
  1 / (Real.exp (beta * omega) - 1)

/-- The squared hyperbolic coefficient of the thermal rapidity is the
Bose--Einstein occupation factor. -/
theorem thermalRapidity_sinh_sq_eq_planckOccupationFactor
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    (Real.sinh (thermalSqueezeRapidity beta omega)) ^ 2 =
      planckOccupationFactor beta omega := by
  let q := thermalPairCreationAmplitude beta omega
  let x := beta * omega
  have hq_bounds := thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
  have hq_den : 1 - q ^ 2 ≠ 0 := by
    have hq_lt := hq_bounds.2
    nlinarith
  have hx_pos : 0 < x := by dsimp [x]; exact mul_pos hbeta homega
  have hexp_gt : 1 < Real.exp x := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hx_pos
  have hexp_den : Real.exp x - 1 ≠ 0 := by linarith
  have hq_sq : q ^ 2 = Real.exp (-x) := by
    dsimp [q, x]
    rw [thermalPairCreationAmplitude, pow_two, ← Real.exp_add]
    congr 1
    ring
  have hexp_cancel : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hfactor : q ^ 2 / (1 - q ^ 2) = 1 / (Real.exp x - 1) := by
    field_simp [hq_den, hexp_den]
    nlinarith [hq_sq, hexp_cancel]
  have hm := thermalRapidity_hyperbolic_moments beta omega hbeta homega
  calc
    (Real.sinh (thermalSqueezeRapidity beta omega)) ^ 2 =
        q ^ 2 / (1 - q ^ 2) := by simpa [q] using hm.1
    _ = 1 / (Real.exp x - 1) := hfactor
    _ = planckOccupationFactor beta omega := by rfl

/-- A scalar geometric level weight. For `0 ≤ q < 1` these are the
normalized Boltzmann weights of a single equally spaced spectrum. This
sequence is not itself a density operator. -/
def geometricLevelWeight (q : ℝ) (n : ℕ) : ℝ :=
  (1 - q) * q ^ n

/-- The scalar geometric level weights are exactly the normalized
Boltzmann weights for the equally spaced levels `n * beta * omega`. -/
theorem thermalGeometricLevelWeight_eq_boltzmann
    (beta omega : ℝ) (n : ℕ) :
    geometricLevelWeight (thermalPairCreationAmplitude beta omega ^ 2) n =
      (1 - Real.exp (-(beta * omega))) *
        (Real.exp (-(beta * omega)) ^ n) := by
  rw [thermalPairCreationAmplitude_sq_eq_boltzmann]
  rfl

/-- The geometric level weights have total mass one for `0 ≤ q < 1`. -/
theorem tsum_geometricLevelWeight_eq_one (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, geometricLevelWeight q n = 1 := by
  change ∑' n : ℕ, (1 - q) * q ^ n = 1
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
  have hq : 1 - q ≠ 0 := by linarith
  field_simp

/-- The squared-mass sum of the normalized geometric weights. It is the
scalar purity of the diagonal sequence, with no operator trace interpretation
assumed. -/
theorem tsum_geometricLevelWeight_sq (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, (geometricLevelWeight q n) ^ 2 = (1 - q) / (1 + q) := by
  change ∑' n : ℕ, ((1 - q) * q ^ n) ^ 2 = (1 - q) / (1 + q)
  have hq2 : q ^ 2 < 1 := by nlinarith [hq0, hq1]
  have hsum : ∑' n : ℕ, (q ^ 2) ^ n = (1 - q ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (sq_nonneg q) hq2
  have hpow (n : ℕ) : (q ^ n) ^ 2 = (q ^ 2) ^ n := by
    calc
      (q ^ n) ^ 2 = q ^ n * q ^ n := by rw [pow_two]
      _ = (q * q) ^ n := by rw [← mul_pow]
      _ = (q ^ 2) ^ n := by congr 1; ring
  calc
    ∑' n : ℕ, (geometricLevelWeight q n) ^ 2 =
        (1 - q) ^ 2 * ∑' n : ℕ, (q ^ 2) ^ n := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro n
          simp only [geometricLevelWeight, mul_pow]
          rw [hpow]
    _ = (1 - q) ^ 2 * (1 - q ^ 2)⁻¹ := by rw [hsum]
    _ = (1 - q) / (1 + q) := by
      have hden : 1 - q ^ 2 ≠ 0 := by nlinarith
      field_simp [hden]
      ring

/-- The first moment of the normalized geometric level weights.  This is a
scalar occupation-number identity; it does not construct a density operator
or identify the series with a Fock-space expectation. -/
theorem tsum_nat_mul_geometricLevelWeight (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, (n : ℝ) * geometricLevelWeight q n = q / (1 - q) := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hmoment := tsum_coe_mul_geometric_of_norm_lt_one hnorm
  change ∑' n : ℕ, (n : ℝ) * ((1 - q) * q ^ n) = q / (1 - q)
  calc
    (∑' n : ℕ, (n : ℝ) * ((1 - q) * q ^ n)) =
        ∑' n : ℕ, (1 - q) * ((n : ℝ) * q ^ n) := by
          apply tsum_congr
          intro n
          ring
    _ = (1 - q) * (∑' n : ℕ, (n : ℝ) * q ^ n) := by rw [tsum_mul_left]
    _ = (1 - q) * (q / (1 - q) ^ 2) := by rw [hmoment]
    _ = q / (1 - q) := by
      have hden : 1 - q ≠ 0 := by linarith
      field_simp [hden]

/-- The raw second moment of the normalized geometric level weights. -/
theorem tsum_nat_sq_mul_geometricLevelWeight (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∑' n : ℕ, (n : ℝ) ^ 2 * geometricLevelWeight q n =
      q * (1 + q) / (1 - q) ^ 2 := by
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq0]; exact hq1
  have hsecond := tsum_sq_mul_geometric_of_norm_lt_one hnorm
  have hsecond' : ∑' n : ℕ, (n : ℝ) ^ 2 * q ^ n =
      q * (1 + q) / (1 - q) ^ 3 := by
    simpa [Nat.cast_pow] using hsecond
  calc
    (∑' n : ℕ, (n : ℝ) ^ 2 * geometricLevelWeight q n) =
        ∑' n : ℕ, (1 - q) * ((n : ℝ) ^ 2 * q ^ n) := by
          apply tsum_congr
          intro n
          simp only [geometricLevelWeight]
          ring
    _ = (1 - q) * (∑' n : ℕ, (n : ℝ) ^ 2 * q ^ n) := by rw [tsum_mul_left]
    _ = (1 - q) * (q * (1 + q) / (1 - q) ^ 3) := by rw [hsecond']
    _ = q * (1 + q) / (1 - q) ^ 2 := by
      have hden : 1 - q ≠ 0 := by linarith
      field_simp [hden]

/-- The variance computed from the first and second scalar moments of the
geometric level weights is `q / (1-q)^2`. -/
theorem geometricLevelWeight_variance (q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * geometricLevelWeight q n) -
        (∑' n : ℕ, (n : ℝ) * geometricLevelWeight q n) ^ 2 =
      q / (1 - q) ^ 2 := by
  rw [tsum_nat_sq_mul_geometricLevelWeight q hq0 hq1,
    tsum_nat_mul_geometricLevelWeight q hq0 hq1]
  have hden : 1 - q ≠ 0 := by linarith
  field_simp [hden]
  ring

/-- At the thermal Boltzmann ratio, the first moment of the scalar geometric
weights is the Bose--Einstein occupation factor. This identifies a sequence
moment with the Planck scalar already defined above; it does not assert a
quantum-state expectation. -/
theorem thermalGeometricLevelWeight_mean
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    ∑' n : ℕ,
        (n : ℝ) * geometricLevelWeight
          (thermalPairCreationAmplitude beta omega ^ 2) n =
      planckOccupationFactor beta omega := by
  let t := thermalPairCreationAmplitude beta omega
  let r := thermalSqueezeRapidity beta omega
  have ht := thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
  have hmean := tsum_nat_mul_geometricLevelWeight (t ^ 2) (sq_nonneg t) (by nlinarith)
  have hhyper := thermalRapidity_hyperbolic_moments beta omega hbeta homega
  calc
    ∑' n : ℕ, (n : ℝ) * geometricLevelWeight
        (thermalPairCreationAmplitude beta omega ^ 2) n =
        t ^ 2 / (1 - t ^ 2) := by simpa [t] using hmean
    _ = (Real.sinh r) ^ 2 := by simpa [t, r] using hhyper.1.symm
    _ = planckOccupationFactor beta omega := by
      simpa [r] using thermalRapidity_sinh_sq_eq_planckOccupationFactor
        beta omega hbeta homega

/-- The scalar number variance of the thermal geometric weights is
`n̄ (1+n̄)`, where `n̄` is the Planck occupation factor. -/
theorem thermalGeometricLevelWeight_variance
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    (∑' n : ℕ, (n : ℝ) ^ 2 * geometricLevelWeight
        (thermalPairCreationAmplitude beta omega ^ 2) n) -
      (∑' n : ℕ, (n : ℝ) * geometricLevelWeight
        (thermalPairCreationAmplitude beta omega ^ 2) n) ^ 2 =
      planckOccupationFactor beta omega *
        (1 + planckOccupationFactor beta omega) := by
  let t := thermalPairCreationAmplitude beta omega
  have ht := thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
  rw [geometricLevelWeight_variance (t ^ 2) (sq_nonneg t) (by nlinarith)]
  have hplanck : planckOccupationFactor beta omega = t ^ 2 / (1 - t ^ 2) := by
    rw [← thermalRapidity_sinh_sq_eq_planckOccupationFactor beta omega hbeta homega]
    simpa [t] using
      (thermalRapidity_hyperbolic_moments beta omega hbeta homega).1
  rw [hplanck]
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hden]
  ring

/-- At the thermal Boltzmann ratio `tanh(r)²`, the squared-mass sum of the
geometric level weights is `sech(2r)`, written as the inverse hyperbolic
cosine. This is a scalar-series purity formula; it does not assert that a
reduced Fock-space density operator has been constructed. -/
theorem thermalGeometricLevelWeight_purity
    (beta omega : ℝ) (hbeta : 0 < beta) (homega : 0 < omega) :
    ∑' n : ℕ,
        (geometricLevelWeight
          (thermalPairCreationAmplitude beta omega ^ 2) n) ^ 2 =
      (Real.cosh (2 * thermalSqueezeRapidity beta omega))⁻¹ := by
  let r := thermalSqueezeRapidity beta omega
  let t := thermalPairCreationAmplitude beta omega
  have ht : 0 < t ∧ t < 1 :=
    thermalPairCreationAmplitude_mem_unitInterval beta omega hbeta homega
  have hq0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hq1 : t ^ 2 < 1 := by nlinarith
  have htnorm : Real.tanh r = t := by
    dsimp [r, t]
    exact tanh_thermalSqueezeRapidity beta omega hbeta homega
  have hcosh : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hden : 1 + (Real.tanh r) ^ 2 ≠ 0 := by positivity
  have hratio :
      (1 - (Real.tanh r) ^ 2) / (1 + (Real.tanh r) ^ 2) =
        (Real.cosh r ^ 2 + Real.sinh r ^ 2)⁻¹ := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    nlinarith [Real.cosh_sq_sub_sinh_sq r]
  have hdouble :
      Real.cosh (2 * r) = Real.cosh r ^ 2 + Real.sinh r ^ 2 := by
    rw [Real.cosh_two_mul]
  calc
    ∑' n : ℕ,
        (geometricLevelWeight (thermalPairCreationAmplitude beta omega ^ 2) n) ^ 2 =
      (1 - t ^ 2) / (1 + t ^ 2) := by
        simpa [t] using tsum_geometricLevelWeight_sq (t ^ 2) hq0 hq1
    _ = (1 - (Real.tanh r) ^ 2) / (1 + (Real.tanh r) ^ 2) := by rw [← htnorm]
    _ = (Real.cosh r ^ 2 + Real.sinh r ^ 2)⁻¹ := hratio
    _ = (Real.cosh (2 * r))⁻¹ := by rw [hdouble]

/-- Hyperbolic rapidity coefficients satisfy the exact normalization required
by the existing two-mode CCR theorem. -/
theorem cosh_sinh_hyperbolic_normalization (r : ℝ) :
    Real.cosh r ^ 2 - Real.sinh r ^ 2 = 1 := by
  exact Real.cosh_sq_sub_sinh_sq r

/-- The existing RPA two-mode CCR is preserved by the hyperbolic coefficients
at any real rapidity. This is the concrete SU(1,1)-type algebraic step; it
asserts no state, trace, or continuum implementability. -/
theorem hyperbolic_squeezed_CCR
    (rpa : PhononRPA ι A) (i j : ι) (r : ℝ) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
      (squeezedAnnihilator rpa i j (Real.cosh r) (Real.sinh r))
      (squeezedCreator rpa i j (Real.cosh r) (Real.sinh r)) = 1 := by
  apply squeezed_CCR
  exact cosh_sinh_hyperbolic_normalization r

/-- The thermal rapidity gives a normalized hyperbolic Bogoliubov transform,
and hence preserves the repository's RPA canonical commutator. -/
theorem thermal_hyperbolic_squeezed_CCR
    (rpa : PhononRPA ι A) (i j : ι) (beta omega : ℝ)
    (hbeta : 0 < beta) (homega : 0 < omega) :
    Real.tanh (thermalSqueezeRapidity beta omega) =
        thermalPairCreationAmplitude beta omega ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
      (squeezedAnnihilator rpa i j
        (Real.cosh (thermalSqueezeRapidity beta omega))
        (Real.sinh (thermalSqueezeRapidity beta omega)))
      (squeezedCreator rpa i j
        (Real.cosh (thermalSqueezeRapidity beta omega))
        (Real.sinh (thermalSqueezeRapidity beta omega))) = 1 := by
  exact ⟨tanh_thermalSqueezeRapidity beta omega hbeta homega,
    hyperbolic_squeezed_CCR rpa i j (thermalSqueezeRapidity beta omega)⟩

/-- The two-mode squeeze preserves the full mixed annihilator/creator CCR
matrix on a pair of distinct modes. The diagonal entries are `1` by
`squeezed_CCR`; both off-diagonal entries vanish by the original cross-mode
CCR relations. This remains an algebraic statement in `PhononRPA`, which
does not carry an adjoint operation or a Fock-space unitary implementer. -/
theorem twoMode_squeezed_CCR
    (rpa : PhononRPA ι A) (i j : ι) (hij : i ≠ j) (u v : ℝ)
    (hnorm : u ^ 2 - v ^ 2 = 1) :
    InfoGeometry.Physics.NuclearPhononRPA.comm
        (squeezedAnnihilator rpa i j u v)
        (squeezedCreator rpa i j u v) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
          (squeezedAnnihilator rpa j i u v)
        (squeezedCreator rpa j i u v) = 1 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
          (squeezedAnnihilator rpa i j u v)
        (squeezedCreator rpa j i u v) = 0 ∧
      InfoGeometry.Physics.NuclearPhononRPA.comm
          (squeezedAnnihilator rpa j i u v)
        (squeezedCreator rpa i j u v) = 0 := by
  have hcross : ∀ (a b : ι), a ≠ b →
      InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q a) (rpa.Qdag b) = 0 := by
    intro a b hab
    simpa [InfoGeometry.Physics.NuclearPhononRPA.comm, hab] using
      rpa.comm_Q_Qdag a b
  have hq : ∀ a : ι,
      InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Q a) (rpa.Q a) = 0 := by
    intro a
    exact rpa.comm_Q_Q a a
  have hqd : ∀ a : ι,
      InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag a) (rpa.Qdag a) = 0 := by
    intro a
    exact rpa.comm_Qdag_Qdag a a
  have hrev : ∀ (a b : ι), a ≠ b →
      InfoGeometry.Physics.NuclearPhononRPA.comm (rpa.Qdag b) (rpa.Q a) = 0 := by
    intro a b hab
    have hab' := hcross a b hab
    dsimp [InfoGeometry.Physics.NuclearPhononRPA.comm] at hab' ⊢
    rw [sub_eq_zero] at hab' ⊢
    exact hab'.symm
  have h01 : InfoGeometry.Physics.NuclearPhononRPA.comm
      (squeezedAnnihilator rpa i j u v)
      (squeezedCreator rpa j i u v) = 0 := by
    rw [squeezedAnnihilator, squeezedCreator, comm_smul_sub_smul,
      hcross i j hij, hq i, hqd j, hrev i j hij]
    simp
  have h10 : InfoGeometry.Physics.NuclearPhononRPA.comm
      (squeezedAnnihilator rpa j i u v)
      (squeezedCreator rpa i j u v) = 0 := by
    rw [squeezedAnnihilator, squeezedCreator, comm_smul_sub_smul,
      hcross j i hij.symm, hq j, hqd i, hrev j i hij.symm]
    simp
  exact ⟨squeezed_CCR rpa i j u v hnorm,
    squeezed_CCR rpa j i u v hnorm, h01, h10⟩

end CCR

section ParityBridge

variable {ι : Type*} [DecidableEq ι]
variable {A : Type*} [Ring A]

/-- In the existing `PhononRPA` carrier, the unnormalized sum/difference
quadratic of the two creator modes minus that of the two annihilator modes is
four times the ordered pair-creation minus pair-annihilation generator.
The commutation hypotheses needed by the generic parity-mode identity follow
from the RPA same-sector commutator laws. This is a finite associative-algebra
identity; it does not assert a Fock-space implementer or a vacuum state. -/
theorem rpa_parityQuadraticDifference_eq_ordered_pair
    (rpa : PhononRPA ι A) (i j : ι) :
    InfoGeometry.Quantum.BosonicTwoModeSqueeze.parityQuadraticDifference
        (rpa.Qdag i) (rpa.Qdag j) (rpa.Q i) (rpa.Q j) =
      4 • (rpa.Qdag i * rpa.Qdag j - rpa.Q i * rpa.Q j) := by
  have hCreateComm : InfoGeometry.Physics.NuclearPhononRPA.comm
      (rpa.Qdag i) (rpa.Qdag j) = 0 := rpa.comm_Qdag_Qdag i j
  have hAnnihilateComm : InfoGeometry.Physics.NuclearPhononRPA.comm
      (rpa.Q i) (rpa.Q j) = 0 := rpa.comm_Q_Q i j
  have hCreate : rpa.Qdag i * rpa.Qdag j = rpa.Qdag j * rpa.Qdag i := by
    exact sub_eq_zero.mp (by
      simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using hCreateComm)
  have hAnnihilate : rpa.Q i * rpa.Q j = rpa.Q j * rpa.Q i := by
    exact sub_eq_zero.mp (by
      simpa [InfoGeometry.Physics.NuclearPhononRPA.comm] using hAnnihilateComm)
  exact InfoGeometry.Quantum.BosonicTwoModeSqueeze.parityQuadraticDifference_eq_pair_generator
    (rpa.Qdag i) (rpa.Qdag j) (rpa.Q i) (rpa.Q j) hCreate hAnnihilate

/-- Scaling the unnormalized sum/difference quadratic by `1/2`, as required
when each mode is normalized by `1 / sqrt 2`, gives twice the ordered pair
generator. The factor of two is the contribution of the two cross terms. -/
theorem rpa_normalized_parityQuadraticDifference_eq_pair
    [Algebra ℝ A]
    (rpa : PhononRPA ι A) (i j : ι) :
    (1 / 2 : ℝ) •
        InfoGeometry.Quantum.BosonicTwoModeSqueeze.parityQuadraticDifference
          (rpa.Qdag i) (rpa.Qdag j) (rpa.Q i) (rpa.Q j) =
      2 • (rpa.Qdag i * rpa.Qdag j - rpa.Q i * rpa.Q j) := by
  rw [rpa_parityQuadraticDifference_eq_ordered_pair]
  module

end ParityBridge

end InfoGeometry.Quantum.BosonicTwoModeSqueezeCCR
