/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Arithmetic.PrimeBoostCompatibility
import InfoGeometry.Canonical.PrimeShearRecovery
import InfoGeometry.Twistor.IncidenceFrameAction

/-!
# Projective normalization and ordered operator recovery

The affine chart `v ↦ [1,v]` is constructed in Mathlib's native real
projectivization. A certified nonzero first coordinate has an explicit
normalization; hence this chart retains a full operator-valued observation,
including its off-diagonal Peirce information.

The two prime/shear observations of an affine noncommutative operator family
therefore still determine its ordered letters after projectivization. A second
chart `p ↦ [p,1-p]` embeds the binary probability parameter into the real
projective spinor line and intertwines reciprocal boosts with the normalized
probability transport. The word "celestial" names this finite real projective
parameter; no complex spacetime or physical observer reconstruction is assumed.
-/

noncomputable section

open scoped Matrix LinearAlgebra.Projectivization

namespace InfoGeometry.Canonical.PrimeCelestialRecovery

open InfoGeometry.Twistor.ProjectiveTwistorIncidence
open InfoGeometry.Twistor.IncidenceFrameAction
open InfoGeometry.Canonical.BoostLogitTransport
open InfoGeometry.Canonical.PrimeShearRecovery
open InfoGeometry.Canonical.LogitKZTransport
open InfoGeometry.Canonical.LogitTransportIdentifiability
open InfoGeometry.Arithmetic.PrimeParityLogit
open InfoGeometry.Algebra.ShearMonodromy

section AffineChart

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem affineLift_ne_zero (v : V) : (1, v) ≠ (0 : ℝ × V) := by
  intro h
  have he := congrArg Prod.fst h
  exact one_ne_zero he

/-- An actual affine chart inside the native projective quotient. -/
def affinePoint (v : V) : ℙ ℝ (ℝ × V) :=
  Projectivization.mk ℝ (1, v) (affineLift_ne_zero v)

/-- The first coordinate fixes the projective scale, retaining every component. -/
theorem affinePoint_injective : Function.Injective (affinePoint (V := V)) := by
  intro v w h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have hc1 : c = 1 := by
    simpa using congrArg Prod.fst hc
  have hv := congrArg Prod.snd hc
  simpa [hc1] using hv.symm

@[simp] theorem affinePoint_eq_iff (v w : V) : affinePoint v = affinePoint w ↔ v = w :=
  affinePoint_injective.eq_iff

/-- A homogeneous representative whose leading coordinate is a native unit. -/
def unitLeadingPoint (c : ℝˣ) (v : V) : ℙ ℝ (ℝ × V) :=
  Projectivization.mk ℝ ((c : ℝ), v) (by
    intro h
    exact c.ne_zero (congrArg Prod.fst h))

/-- Normalize any representative with a certified invertible first coordinate. -/
theorem unitLeadingPoint_normalize (c : ℝˣ) (v : V) :
    unitLeadingPoint c v = affinePoint ((↑(c⁻¹) : ℝ) • v) := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  refine ⟨(c : ℝ), ?_⟩
  apply Prod.ext
  · simp
  · simp [smul_smul]

/-- A common nonzero scale changes the representative, not the observation. -/
theorem unitLeadingPoint_scaled (c : ℝˣ) (v : V) :
    unitLeadingPoint c ((c : ℝ) • v) = affinePoint v := by
  rw [unitLeadingPoint_normalize, smul_smul]
  simp

/-- Equality of homogeneous observations is exactly equality after normalization. -/
theorem unitLeadingPoint_eq_iff (c d : ℝˣ) (v w : V) :
    unitLeadingPoint c v = unitLeadingPoint d w ↔
      (↑(c⁻¹) : ℝ) • v = (↑(d⁻¹) : ℝ) • w := by
  rw [unitLeadingPoint_normalize, unitLeadingPoint_normalize, affinePoint_eq_iff]

end AffineChart

section BinaryProjectiveChart

/-- A unit-total real spinor; its two coordinates may be any affine parameter. -/
def probabilitySpinor (p : ℝ) : Spinor := ![p, 1 - p]

theorem probabilitySpinor_ne_zero (p : ℝ) : probabilitySpinor p ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [probabilitySpinor] at h0 h1
  linarith

/-- The native projective spinor of a binary probability parameter. -/
def probabilityDirection (p : ℝ) : ProjectiveSpinor :=
  Projectivization.mk ℝ (probabilitySpinor p) (probabilitySpinor_ne_zero p)

/-- Unit total weight removes the projective scale ambiguity. -/
theorem probabilityDirection_injective : Function.Injective probabilityDirection := by
  intro p q h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).1 h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp only [probabilitySpinor, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h0 h1
  have hc1 : c = 1 := by nlinarith only [h0, h1]
  simpa [hc1] using h0.symm

/-- Embed the probability parameter into the incidence line at `X`. -/
def celestialPoint (X : Point) (p : ℝ) : ProjectiveTwistor :=
  projectiveIncidenceMap X (probabilityDirection p)

theorem celestialPoint_injective (X : Point) : Function.Injective (celestialPoint X) :=
  (projectiveIncidenceMap_injective X).comp probabilityDirection_injective

theorem celestialPoint_mem_line (X : Point) (p : ℝ) :
    celestialPoint X p ∈ projectiveLine X :=
  projectiveIncidenceMap_mem X (probabilityDirection p)

/-- The native projective action induced by the reciprocal boost equivalence. -/
def projectiveBoost (r : ℝ) : ProjectiveSpinor ≃ ProjectiveSpinor :=
  projectivizeLinearEquiv (nullBoostLinearEquiv r)

/-- Normalization of positive weights is equality in the native projective quotient. -/
theorem positiveWeights_projective_normalize (w : PositiveNullCoordinates) :
    Projectivization.mk ℝ w.1 (by
      intro h
      exact (ne_of_gt w.2.1) (congrFun h 0)) =
      probabilityDirection (normalize w) := by
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  refine ⟨w.1 0 + w.1 1, ?_⟩
  have hs : w.1 0 + w.1 1 ≠ 0 := ne_of_gt (add_pos w.2.1 w.2.2)
  funext i
  fin_cases i
  · change (w.1 0 + w.1 1) * (w.1 0 / (w.1 0 + w.1 1)) = w.1 0
    field_simp [hs]
  · change (w.1 0 + w.1 1) * (1 - normalize w) = w.1 1
    rw [one_sub_normalize]
    field_simp [hs]

/-- The quotient action and logistic transport commute on interior probabilities. -/
theorem projectiveBoost_probabilityDirection (r p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    projectiveBoost r (probabilityDirection p) =
      probabilityDirection (transport r p) := by
  change Projectivization.mk ℝ (boost r (binaryWeights p hp)).1 _ = _
  rw [positiveWeights_projective_normalize, ← transport_eq_normalize r p hp]

/-- The same compatibility after the actual incidence embedding. -/
theorem incidence_projectiveBoost (X : Point) (r p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    projectiveIncidenceMap X (projectiveBoost r (probabilityDirection p)) =
      celestialPoint X (transport r p) := by
  rw [projectiveBoost_probabilityDirection r p hp]
  rfl

end BinaryProjectiveChart

section OperatorRecovery

variable {A : Type*} [Ring A] [Algebra ℝ A] {e : A}

/-- Retain both operator-valued Peirce readings in an affine projective chart. -/
def projectiveObservation (he : IsIdempotentElem e) (k : A) : ℙ ℝ (ℝ × (A × A)) :=
  affinePoint (observe he k)

theorem projectiveObservation_injective (he : IsIdempotentElem e) :
    Function.Injective (projectiveObservation he) := by
  intro k l h
  have ho : observe he k = observe he l := affinePoint_injective h
  calc
    k = (observe he k).1 + (4 : ℝ)⁻¹ • (observe he k).2 := (recover_sample he k).symm
    _ = (observe he l).1 + (4 : ℝ)⁻¹ • (observe he l).2 := by rw [ho]
    _ = l := recover_sample he l

/-- Scale-independent projective observation at two specified parameters. -/
def projectiveSamples (he : IsIdempotentElem e) (p q : ℝ) (xy : A × A) :
    (ℙ ℝ (ℝ × (A × A))) × (ℙ ℝ (ℝ × (A × A))) :=
  (projectiveObservation he (mixture xy.1 xy.2 p),
   projectiveObservation he (mixture xy.1 xy.2 q))

/-- Projectivization loses no ordered-letter information on the normalized chart. -/
theorem projectiveSamples_injective (he : IsIdempotentElem e) {p q : ℝ} (hpq : p ≠ q) :
    Function.Injective (projectiveSamples he p q) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h0 := projectiveObservation_injective he (congrArg Prod.fst h)
  have h1 := projectiveObservation_injective he (congrArg Prod.snd h)
  obtain ⟨ha, hb⟩ := (two_samples_iff a b c d hpq).1 ⟨h0, h1⟩
  exact Prod.ext ha hb

/-- The arithmetic prime sample and the expanding shear sample give ordered recovery. -/
theorem primeCelestialSamples_injective (he : IsIdempotentElem e)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    Function.Injective (projectiveSamples he (primeOddMass (r : ℕ) β) (lambdaPlus / 3)) := by
  obtain ⟨h0, h1⟩ := sample_separation r hr hb
  exact projectiveSamples_injective he (h0.trans h1).ne

/-- Ordered recovery with the prime sample expressed by its factorization sum. -/
theorem primeCelestialSamples_factorization_injective (he : IsIdempotentElem e)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    Function.Injective (projectiveSamples he (∑' n, oddWeight r β n) probability) := by
  simpa only [
    InfoGeometry.Arithmetic.PrimeBoostCompatibility.factorizationOddMass_eq_primeOddMass r hr hb,
    InfoGeometry.Algebra.ShearMonodromy.probability] using
      primeCelestialSamples_injective he r hr hb

/-- The two sampling parameters are also distinct actual projective incidence points. -/
theorem prime_shear_celestialPoints_ne (X : Point)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    celestialPoint X (primeOddMass (r : ℕ) β) ≠ celestialPoint X (lambdaPlus / 3) := by
  obtain ⟨h0, h1⟩ := sample_separation r hr hb
  exact (celestialPoint_injective X).ne (h0.trans h1).ne

/-- The two actual projective points remain distinct with the raw factorization mass. -/
theorem prime_shear_celestialPoints_factorization_ne (X : Point)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    celestialPoint X (∑' n, oddWeight r β n) ≠ celestialPoint X probability := by
  simpa only [
    InfoGeometry.Arithmetic.PrimeBoostCompatibility.factorizationOddMass_eq_primeOddMass r hr hb,
    InfoGeometry.Algebra.ShearMonodromy.probability] using
      prime_shear_celestialPoints_ne X r hr hb

/-- The uniquely specified arithmetic boost reaches the shear sampling point
on the actual projective incidence line. -/
theorem prime_to_shear_incidence (X : Point)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    projectiveIncidenceMap X
        (projectiveBoost (InfoGeometry.Arithmetic.PrimeBoostCompatibility.shearRapidity r β)
          (probabilityDirection (primeOddMass (r : ℕ) β))) =
      celestialPoint X (lambdaPlus / 3) := by
  rw [incidence_projectiveBoost X _ _
    (InfoGeometry.Arithmetic.PrimeBoostCompatibility.primeMass_mem_Ioo r hr hb),
    InfoGeometry.Arithmetic.PrimeBoostCompatibility.transport_primeMass_to_shear r hr hb]

/-- The incidence transport stated using the factorization-indexed prime mass. -/
theorem prime_to_shear_incidence_factorization (X : Point)
    (r : ℕ+) (hr : Nat.Prime r) {β : ℝ} (hb : 1 < β) :
    projectiveIncidenceMap X
        (projectiveBoost (InfoGeometry.Arithmetic.PrimeBoostCompatibility.shearRapidity r β)
          (probabilityDirection (∑' n, oddWeight r β n))) =
      celestialPoint X probability := by
  simpa only [
    InfoGeometry.Arithmetic.PrimeBoostCompatibility.factorizationOddMass_eq_primeOddMass r hr hb,
    InfoGeometry.Algebra.ShearMonodromy.probability] using
      prime_to_shear_incidence X r hr hb

end OperatorRecovery

end InfoGeometry.Canonical.PrimeCelestialRecovery
