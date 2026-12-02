/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
InfoGeometry/Arithmetic/ProjectiveWeylGauge.lean

Weyl-gauge decomposition sockets for projective arithmetic KL readouts.

This module reuses the finite shape/scale KL machinery from
`PrimitiveProjectiveRays` and the compact temperature coordinate from
`ProjectiveTemperature`, and proves:
* Gibbs' / Jensen's inequality `kl_divergence_nonneg` and strict zero characterization
  `kl_divergence_eq_zero_iff`,
* the global unnormalized shape-plus-scale KL decomposition theorem
  `unnormalizedKL_shape_scale_decomposition` and nonnegativity `unnormalizedKL_nonneg`,
* exact Itakura--Saito divergence nonnegativity, zero criterion, and scale invariance, and
* partial zeta sum monotonicity and upper bounds on `[1, ∞) ∩ support`.
-/

import InfoGeometry.Canonical.SelfDualNormalConeBridge
import InfoGeometry.Arithmetic.PrimitiveProjectiveRays
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Arithmetic.ProjectiveRelativeEntropy
import InfoGeometry.Thermodynamics.ProjectiveTemperature

noncomputable section

namespace InfoGeometry.Arithmetic.ProjectiveWeylGauge

open InfoGeometry.Arithmetic.PrimitiveProjectiveRays
open InfoGeometry.Arithmetic.ProjectiveRelativeEntropy
open InfoGeometry.Thermodynamics.ProjectiveTemperature

/-! ## 1. Scale and shape readouts in projective temperature -/

/-- Projective Weyl thermal mass, evaluated at `β = u⁻¹`. -/
def projectiveWeylThermalMass
    (counts : CountProfile) (support : Finset ℕ) (u : ℝ) : ℝ :=
  finiteArithmeticPartition counts support (betaInvert u)

/-- Projective scale-invariant arithmetic shape, evaluated at `β = u⁻¹`. -/
def projectiveArithmeticShape
    (counts : CountProfile) (support : Finset ℕ) (u : ℝ) : CountProfile :=
  finiteArithmeticNormalizedRay counts support (betaInvert u)

/-- The projective Weyl mass is the finite partition at inverted temperature. -/
theorem projectiveWeylThermalMass_eq
    (counts : CountProfile) (support : Finset ℕ) (u : ℝ) :
    projectiveWeylThermalMass counts support u =
      finiteArithmeticPartition counts support (betaInvert u) := by
  rfl

/-- The projective arithmetic shape is the normalized finite ray at inverted temperature. -/
theorem projectiveArithmeticShape_eq
    (counts : CountProfile) (support : Finset ℕ) (u : ℝ) :
    projectiveArithmeticShape counts support u =
      finiteArithmeticNormalizedRay counts support (betaInvert u) := by
  rfl

/-- Projective arithmetic shape is invariant under nonzero global rescaling of counts. -/
theorem projectiveArithmeticShape_scale_counts
    (counts : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    projectiveArithmeticShape (fun n => c * counts n) support u =
      projectiveArithmeticShape counts support u := by
  simpa [projectiveArithmeticShape] using
    finiteArithmeticNormalizedRay_scale_counts counts support (betaInvert u) c hc

/-! ## 2. Abstract scale-invariant readouts -/

/--
A readout of arithmetic shapes which is invariant under Weyl rescaling of the
count profile.
-/
def ScaleInvariantReadout :=
  {readout : CountProfile → Finset ℕ → ℝ → ℝ //
    ∀ (counts : CountProfile) (support : Finset ℕ) (u c : ℝ),
      c ≠ 0 →
        readout (fun n => c * counts n) support u =
          readout counts support u}

namespace ScaleInvariantReadout

variable (R : ScaleInvariantReadout)

abbrev readout : CountProfile → Finset ℕ → ℝ → ℝ := R.1

theorem scale_invariant
    (counts : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout (fun n => c * counts n) support u =
      R.readout counts support u :=
  R.2 counts support u c hc

def mk
    (readout : CountProfile → Finset ℕ → ℝ → ℝ)
    (scale_invariant :
      ∀ (counts : CountProfile) (support : Finset ℕ) (u c : ℝ),
        c ≠ 0 →
          readout (fun n => c * counts n) support u =
            readout counts support u) :
    ScaleInvariantReadout :=
  ⟨readout, scale_invariant⟩

/-- Re-export scale invariance for a supplied shape/core readout. -/
theorem readout_scale_invariant
    (counts : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout (fun n => c * counts n) support u =
      R.readout counts support u :=
  R.scale_invariant counts support u c hc

end ScaleInvariantReadout

/-! ## 2A. Pairwise scale-invariant Itakura-Saito shape readout -/

/--
A pairwise readout of arithmetic shapes which is invariant under independent
nonzero Weyl rescaling of either count profile.
-/
def PairScaleInvariantReadout :=
  {readout : CountProfile → CountProfile → Finset ℕ → ℝ → ℝ //
    (∀ (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ),
      c ≠ 0 →
        readout (fun n => c * counts₁ n) counts₂ support u =
          readout counts₁ counts₂ support u) ∧
    (∀ (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ),
      c ≠ 0 →
        readout counts₁ (fun n => c * counts₂ n) support u =
          readout counts₁ counts₂ support u)}

namespace PairScaleInvariantReadout

variable (R : PairScaleInvariantReadout)

abbrev readout : CountProfile → CountProfile → Finset ℕ → ℝ → ℝ := R.1

theorem scale_invariant_left
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout (fun n => c * counts₁ n) counts₂ support u =
      R.readout counts₁ counts₂ support u :=
  R.2.1 counts₁ counts₂ support u c hc

theorem scale_invariant_right
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout counts₁ (fun n => c * counts₂ n) support u =
      R.readout counts₁ counts₂ support u :=
  R.2.2 counts₁ counts₂ support u c hc

def mk
    (readout : CountProfile → CountProfile → Finset ℕ → ℝ → ℝ)
    (scale_invariant_left :
      ∀ (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ),
        c ≠ 0 →
          readout (fun n => c * counts₁ n) counts₂ support u =
            readout counts₁ counts₂ support u)
    (scale_invariant_right :
      ∀ (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ),
        c ≠ 0 →
          readout counts₁ (fun n => c * counts₂ n) support u =
            readout counts₁ counts₂ support u) :
    PairScaleInvariantReadout :=
  ⟨readout, ⟨scale_invariant_left, scale_invariant_right⟩⟩

/-- Re-export left scale invariance. -/
theorem readout_scale_invariant_left
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout (fun n => c * counts₁ n) counts₂ support u =
      R.readout counts₁ counts₂ support u :=
  R.scale_invariant_left counts₁ counts₂ support u c hc

/-- Re-export right scale invariance. -/
theorem readout_scale_invariant_right
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    R.readout counts₁ (fun n => c * counts₂ n) support u =
      R.readout counts₁ counts₂ support u :=
  R.scale_invariant_right counts₁ counts₂ support u c hc

end PairScaleInvariantReadout

/--
Projective Itakura-Saito distance between two normalized arithmetic shapes.

The inputs to `scalarItakuraSaitoDivergence` are the projective shapes, not the
raw count profiles, so the readout is insensitive to Weyl rescaling of either
profile.
-/
def projectiveItakuraSaitoDistance
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u : ℝ) : ℝ :=
  Finset.sum support (fun n =>
    scalarItakuraSaitoDivergence
      (projectiveArithmeticShape counts₁ support u n)
      (projectiveArithmeticShape counts₂ support u n))

/-- The projective Itakura-Saito distance is invariant under left Weyl rescaling. -/
theorem projectiveItakuraSaitoDistance_scale_left
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    projectiveItakuraSaitoDistance (fun n => c * counts₁ n) counts₂ support u =
      projectiveItakuraSaitoDistance counts₁ counts₂ support u := by
  unfold projectiveItakuraSaitoDistance
  rw [projectiveArithmeticShape_scale_counts counts₁ support u c hc]

/-- The projective Itakura-Saito distance is invariant under right Weyl rescaling. -/
theorem projectiveItakuraSaitoDistance_scale_right
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u c : ℝ)
    (hc : c ≠ 0) :
    projectiveItakuraSaitoDistance counts₁ (fun n => c * counts₂ n) support u =
      projectiveItakuraSaitoDistance counts₁ counts₂ support u := by
  unfold projectiveItakuraSaitoDistance
  rw [projectiveArithmeticShape_scale_counts counts₂ support u c hc]

/-- Itakura-Saito distance as a pairwise scale-invariant shape readout. -/
def itakuraSaitoDistanceReadout : PairScaleInvariantReadout :=
  PairScaleInvariantReadout.mk projectiveItakuraSaitoDistance (by
    intro counts₁ counts₂ support u c hc
    exact projectiveItakuraSaitoDistance_scale_left counts₁ counts₂ support u c hc) (by
    intro counts₁ counts₂ support u c hc
    exact projectiveItakuraSaitoDistance_scale_right counts₁ counts₂ support u c hc)

/-! ## 3. Weyl-gauge KL decomposition witness -/

/--
Proof-carrying Weyl-gauge decomposition of a finite arithmetic KL readout.

The existing `FiniteShapeScaleKLDecomposition` supplies the additive
shape-plus-scale split.  This structure additionally records a model-specific
factorization into a Weyl thermal scale and a scale-invariant shape core.
-/
structure ProjectiveWeylGaugeDecomposition
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u : ℝ) where
  /-- Total KL-style readout in the compact projective coordinate. -/
  totalKL : ℝ

  /-- Weyl thermal scale factor. -/
  weylScaleFactor : ℝ

  /-- Scale-invariant spectral/shape core. -/
  shapeCore : ℝ

  /-- Optional scalar/scale KL contribution from the finite shape-scale packet. -/
  scalarCore : ℝ

  /-- Additive finite shape/scale KL packet at `β = u⁻¹`. -/
  shapeScale :
    FiniteShapeScaleKLDecomposition counts₁ counts₂ support (betaInvert u)

  /-- The total readout is the finite unnormalized KL expression. -/
  totalKL_eq_finiteKL :
    totalKL =
      finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u)

  /-- The supplied shape core agrees with the finite shape packet. -/
  shapeCore_eq_shapeKL :
    shapeCore = shapeScale.shapeKL

  /-- The supplied scalar core agrees with the finite scalar packet. -/
  scalarCore_eq_scalarKL :
    scalarCore = shapeScale.scalarKL

  /--
  Weyl gauge factorization law.

  This is supplied as data; it is not derived here from logarithm-splitting or
  positivity hypotheses.
  -/
  totalKL_eq_weylScale_mul_shapeCore :
    totalKL = weylScaleFactor * shapeCore

namespace ProjectiveWeylGaugeDecomposition

variable {counts₁ counts₂ : CountProfile} {support : Finset ℕ} {u : ℝ}
variable (D : ProjectiveWeylGaugeDecomposition counts₁ counts₂ support u)

/-- Re-export total KL as the finite unnormalized arithmetic KL expression. -/
theorem total_eq_finiteKL :
    D.totalKL =
      finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u) :=
  D.totalKL_eq_finiteKL

/-- Re-export the additive shape-plus-scale decomposition. -/
theorem finiteKL_eq_shape_plus_scalar :
    finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u) =
      D.shapeCore + D.scalarCore := by
  have h :=
    D.shapeScale.finiteUnnormalizedKL_eq_shape_plus_scalar
  rw [← D.shapeCore_eq_shapeKL, ← D.scalarCore_eq_scalarKL] at h
  exact h

/-- Re-export the Weyl factorization law. -/
theorem total_eq_weyl_mul_shape :
    D.totalKL = D.weylScaleFactor * D.shapeCore :=
  D.totalKL_eq_weylScale_mul_shapeCore

/-- The finite KL expression equals the supplied Weyl factorization. -/
theorem finiteKL_eq_weyl_mul_shape :
    finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u) =
      D.weylScaleFactor * D.shapeCore := by
  calc
    finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u)
        = D.totalKL := by
            rw [D.totalKL_eq_finiteKL]
    _ = D.weylScaleFactor * D.shapeCore :=
            D.total_eq_weyl_mul_shape

end ProjectiveWeylGaugeDecomposition

/-! ## 4. State-space calibration -/

/--
State-space calibration for projective Weyl-gauge KL decompositions.
-/
structure ProjectiveWeylGaugeCalibration
    (State : Type*) where
  /-- Encode a pair of arithmetic count profiles and finite support as a model state. -/
  stateOfProfiles :
    CountProfile → CountProfile → Finset ℕ → State

  /-- Model-specific total KL readout. -/
  totalReadout : State → ℝ → ℝ

  /-- Model-specific Weyl scale readout. -/
  weylScaleReadout : State → ℝ → ℝ

  /-- Model-specific scale-invariant shape-core readout. -/
  shapeCoreReadout : State → ℝ → ℝ

  /-- Supplied Weyl decomposition witness for every finite profile pair. -/
  decompositionOf :
    ∀ counts₁ counts₂ : CountProfile, ∀ support : Finset ℕ, ∀ u : ℝ,
      ProjectiveWeylGaugeDecomposition counts₁ counts₂ support u

  /-- Total readout agrees with the supplied finite decomposition. -/
  total_eq_decomposition :
    ∀ counts₁ counts₂ support u,
      totalReadout (stateOfProfiles counts₁ counts₂ support) u =
        (decompositionOf counts₁ counts₂ support u).totalKL

  /-- Weyl-scale readout agrees with the supplied finite decomposition. -/
  scale_eq_decomposition :
    ∀ counts₁ counts₂ support u,
      weylScaleReadout (stateOfProfiles counts₁ counts₂ support) u =
        (decompositionOf counts₁ counts₂ support u).weylScaleFactor

  /-- Shape-core readout agrees with the supplied finite decomposition. -/
  shape_eq_decomposition :
    ∀ counts₁ counts₂ support u,
      shapeCoreReadout (stateOfProfiles counts₁ counts₂ support) u =
        (decompositionOf counts₁ counts₂ support u).shapeCore

namespace ProjectiveWeylGaugeCalibration

variable {State : Type*}
variable (C : ProjectiveWeylGaugeCalibration State)

/-- Calibrated total readout equals the finite arithmetic KL expression. -/
theorem total_eq_finiteKL
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u : ℝ) :
    C.totalReadout (C.stateOfProfiles counts₁ counts₂ support) u =
      finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u) := by
  let D := C.decompositionOf counts₁ counts₂ support u
  calc
    C.totalReadout (C.stateOfProfiles counts₁ counts₂ support) u
        = D.totalKL := by
            exact C.total_eq_decomposition counts₁ counts₂ support u
    _ = finiteUnnormalizedKLDivergence counts₁ counts₂ support (betaInvert u) :=
            D.total_eq_finiteKL

/-- Calibrated total readout factors into Weyl scale times shape core. -/
theorem total_eq_scale_mul_shape
    (counts₁ counts₂ : CountProfile) (support : Finset ℕ) (u : ℝ) :
    C.totalReadout (C.stateOfProfiles counts₁ counts₂ support) u =
      C.weylScaleReadout (C.stateOfProfiles counts₁ counts₂ support) u *
        C.shapeCoreReadout (C.stateOfProfiles counts₁ counts₂ support) u := by
  let D := C.decompositionOf counts₁ counts₂ support u
  calc
    C.totalReadout (C.stateOfProfiles counts₁ counts₂ support) u
        = D.totalKL := by
            exact C.total_eq_decomposition counts₁ counts₂ support u
    _ = D.weylScaleFactor * D.shapeCore :=
            D.total_eq_weyl_mul_shape
    _ =
      C.weylScaleReadout (C.stateOfProfiles counts₁ counts₂ support) u *
        C.shapeCoreReadout (C.stateOfProfiles counts₁ counts₂ support) u := by
          rw [C.scale_eq_decomposition counts₁ counts₂ support u,
              C.shape_eq_decomposition counts₁ counts₂ support u]

end ProjectiveWeylGaugeCalibration

/-! ## 5. Global KL/Jensen inequalities, Itakura--Saito theorem, and zeta estimates -/

section AnalyticDivergenceTheorems

private theorem kl_term_le (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    p - q ≤ p * Real.log (p / q) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq hp)
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  have hneg : p * (1 - q / p) ≤ p * (-Real.log (q / p)) := by
    calc
      p * (1 - q / p) = -(p * (q / p - 1)) := by ring
      _ ≤ -(p * Real.log (q / p)) := neg_le_neg hmul
      _ = p * (-Real.log (q / p)) := by ring
  have hlog_ratio : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    ring
  have hscale : p * (1 - q / p) = p - q := by field_simp [hp.ne']
  rw [hlog_ratio]
  linarith

private theorem kl_term_lt (p q : ℝ) (hp : 0 < p) (hq : 0 < q)
    (hne : p ≠ q) :
    p - q < p * Real.log (p / q) := by
  have hratio_ne : q / p ≠ 1 := by
    intro h
    apply hne
    exact (eq_of_div_eq_one h).symm
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hq hp) hratio_ne
  have hmul := mul_lt_mul_of_pos_left hlog hp
  have hneg : p * (1 - q / p) < p * (-Real.log (q / p)) := by
    calc
      p * (1 - q / p) = -(p * (q / p - 1)) := by ring
      _ < -(p * Real.log (q / p)) := by nlinarith
      _ = p * (-Real.log (q / p)) := by ring
  have hlog_ratio : Real.log (p / q) = -Real.log (q / p) := by
    rw [Real.log_div hp.ne' hq.ne', Real.log_div hq.ne' hp.ne']
    ring
  have hscale : p * (1 - q / p) = p - q := by field_simp [hp.ne']
  rw [hlog_ratio]
  linarith

/-- **Gibbs' / Jensen's Inequality for KL Divergence**:
for positive distributions `p, q` with equal finite mass on `support`, `D_KL(p ‖ q) ≥ 0`. -/
theorem kl_divergence_nonneg
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n)
    (hsum : ∑ n ∈ support, p n = ∑ n ∈ support, q n) :
    0 ≤ ∑ n ∈ support, p n * Real.log (p n / q n) := by
  have hterm : ∀ n ∈ support, p n - q n ≤ p n * Real.log (p n / q n) := by
    intro n hn
    exact kl_term_le (p n) (q n) (hp n hn) (hq n hn)
  calc (0 : ℝ) = ∑ n ∈ support, p n - ∑ n ∈ support, q n := sub_eq_zero.mpr hsum |>.symm
    _ = ∑ n ∈ support, (p n - q n) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ support, p n * Real.log (p n / q n) := Finset.sum_le_sum hterm

/-- **Strict Gibbs/KL Identity Criterion**: `D_KL(p ‖ q) = 0 ↔ ∀ n ∈ support, p n = q n`. -/
theorem kl_divergence_eq_zero_iff
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n)
    (hsum : ∑ n ∈ support, p n = ∑ n ∈ support, q n) :
    ∑ n ∈ support, p n * Real.log (p n / q n) = 0 ↔ ∀ n ∈ support, p n = q n := by
  constructor
  · intro hzero n hn
    have hterm : ∀ m ∈ support, 0 ≤ p m * Real.log (p m / q m) - (p m - q m) := by
      intro m hm
      have hle := kl_term_le (p m) (q m) (hp m hm) (hq m hm)
      linarith
    have htot : ∑ m ∈ support, (p m * Real.log (p m / q m) - (p m - q m)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum, sub_self, sub_zero, hzero]
    have hzero_n : p n * Real.log (p n / q n) - (p n - q n) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm).mp htot n hn
    by_contra hne
    have hpn := hp n hn
    have hqn := hq n hn
    have hgt := kl_term_lt (p n) (q n) hpn hqn (by
      intro heq
      exact hne heq)
    linarith
  · intro heq
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [heq n hn, div_self (hq n hn).ne', Real.log_one, mul_zero]

/-- Unnormalized Bregman/KL divergence `∑ (p log(p/q) - p + q)`. -/
def unnormalizedKL (p q : ℕ → ℝ) (support : Finset ℕ) : ℝ :=
  ∑ n ∈ support, (p n * Real.log (p n / q n) - p n + q n)

/-- **Global Unnormalized Shape-Plus-Scale KL Decomposition Theorem**:
`KL_unnorm(p ‖ q) = M(p) · KL_norm(p̂ ‖ q̂) + (M(p) log(M(p)/M(q)) - M(p) + M(q))`. -/
theorem unnormalizedKL_shape_scale_decomposition
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n)
    (hP : 0 < ∑ n ∈ support, p n) (hQ : 0 < ∑ n ∈ support, q n) :
    unnormalizedKL p q support =
      (∑ n ∈ support, p n) *
        (∑ n ∈ support,
          (p n / ∑ m ∈ support, p m) *
            Real.log ((p n / ∑ m ∈ support, p m) / (q n / ∑ m ∈ support, q m))) +
        ((∑ n ∈ support, p n) * Real.log ((∑ n ∈ support, p n) / (∑ n ∈ support, q n)) -
          (∑ n ∈ support, p n) + (∑ n ∈ support, q n)) := by
  set P := ∑ n ∈ support, p n
  set Q := ∑ n ∈ support, q n
  have hshape : P * (∑ n ∈ support, (p n / P) * Real.log ((p n / P) / (q n / Q))) =
      (∑ n ∈ support, p n * Real.log (p n / q n)) - P * Real.log (P / Q) := by
    rw [Finset.mul_sum]
    have hterm : ∀ n ∈ support,
        P * ((p n / P) * Real.log ((p n / P) / (q n / Q))) =
          p n * Real.log (p n / q n) - p n * Real.log (P / Q) := by
      intro n hn
      have hpn := hp n hn
      have hqn := hq n hn
      rw [show (p n / P) / (q n / Q) = (p n / q n) / (P / Q) by field_simp [hP.ne', hQ.ne', hqn.ne']]
      rw [Real.log_div (div_pos hpn hqn).ne' (div_pos hP hQ).ne']
      field_simp [hP.ne']
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hshape]
  unfold unnormalizedKL
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem unnormalizedKL_nonneg
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n) :
    0 ≤ unnormalizedKL p q support := by
  refine Finset.sum_nonneg fun n hn => ?_
  have hpn := hp n hn
  have hqn := hq n hn
  have hle := kl_term_le (p n) (q n) hpn hqn
  linarith

/-- Global Itakura--Saito spectral divergence `∑ (p/q - log(p/q) - 1)`. -/
def itakuraSaitoDiv (p q : ℕ → ℝ) (support : Finset ℕ) : ℝ :=
  ∑ n ∈ support, (p n / q n - Real.log (p n / q n) - 1)

theorem itakuraSaitoDiv_nonneg
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n) :
    0 ≤ itakuraSaitoDiv p q support := by
  refine Finset.sum_nonneg fun n hn => ?_
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hp n hn) (hq n hn))
  linarith

theorem itakuraSaitoDiv_eq_zero_iff
    (p q : ℕ → ℝ) (support : Finset ℕ)
    (hp : ∀ n ∈ support, 0 < p n) (hq : ∀ n ∈ support, 0 < q n) :
    itakuraSaitoDiv p q support = 0 ↔ ∀ n ∈ support, p n = q n := by
  have hnn : ∀ n ∈ support, 0 ≤ p n / q n - Real.log (p n / q n) - 1 := fun n hn => by
    linarith [Real.log_le_sub_one_of_pos (div_pos (hp n hn) (hq n hn))]
  rw [itakuraSaitoDiv, Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h n hn
    by_contra hne
    have hdiv : p n / q n ≠ 1 := fun hd => hne (eq_of_div_eq_one hd)
    have hlt := Real.log_lt_sub_one_of_pos (div_pos (hp n hn) (hq n hn)) hdiv
    have hn0 := h n hn
    linarith
  · intro h n hn
    rw [h n hn, div_self (hq n hn).ne', Real.log_one]
    ring

theorem itakuraSaitoDiv_scale_invariant
    (p q : ℕ → ℝ) (support : Finset ℕ) (c : ℝ) (hc : c ≠ 0) :
    itakuraSaitoDiv (fun n => c * p n) (fun n => c * q n) support =
      itakuraSaitoDiv p q support := by
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [mul_div_mul_left _ _ hc]

/-- Finite partial Dirichlet/zeta partition sum `∑_{n ∈ support} n^{-β}`. -/
def partialZetaSum (support : Finset ℕ) (β : ℝ) : ℝ :=
  ∑ n ∈ support, (n : ℝ) ^ (-β)

theorem partialZetaSum_antitone_of_pos
    (support : Finset ℕ) (hsupp : ∀ n ∈ support, 1 ≤ n)
    {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂) :
    partialZetaSum support β₂ ≤ partialZetaSum support β₁ := by
  refine Finset.sum_le_sum fun n hn => ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsupp n hn
  exact Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg hβ)

theorem partialZetaSum_le_card
    (support : Finset ℕ) (hsupp : ∀ n ∈ support, 1 ≤ n)
    {β : ℝ} (hβ : 0 ≤ β) :
    partialZetaSum support β ≤ support.card := by
  calc partialZetaSum support β ≤ partialZetaSum support 0 :=
        partialZetaSum_antitone_of_pos support hsupp hβ
    _ = support.card := by simp [partialZetaSum]

end AnalyticDivergenceTheorems

end InfoGeometry.Arithmetic.ProjectiveWeylGauge
