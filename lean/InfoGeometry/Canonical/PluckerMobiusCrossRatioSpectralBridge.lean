/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CStarTowerModularFlowKMSBridge
import InfoGeometry.Canonical.ObservableTransportObstructionBridge
import InfoGeometry.Twistor.PluckerGraphChartEquiv
import Mathlib.Tactic

/-!
# Plücker Chart, Noncommutative Möbius Cross-Ratio & Spectral Permanence on the C⋆ Tower

Connects the normalized complex Klein–Plücker chart, the noncommutative `GL₂` Möbius action
and cross-ratio (`ObservableTransportObstructionBridge`), and full non-normal C⋆ spectral
permanence (`CStarTowerModularFlowKMSBridge`):

1. **Complex Klein–Plücker Chart ↔ `CStarMatrixStage 1`**:
   Builds the exact bijection `pluckerChartToCStar1` / `cstar1ToPluckerChart` between
   `{P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1}` and `CStarMatrixStage 1`.
2. **Spectral & Trace Invariance of Noncommutative Möbius Cross-Ratios**:
   Proves that under any invertible noncommutative `GL₂` Möbius transformation `mobius A B C D`,
   the cross-ratio spectrum `spectrum ℂ (ncCrossRatio ...)` and normalized trace state
   `(cstarMatrixTraceState i).functional (ncCrossRatio ...)` are strictly invariant, and stay
   invariant under simultaneous `modularFlow Δ t` evolution and tensor-tower refinement
   `cstarConcreteMap hij`.
3. **Nontrivial Gauge-Conjugation Witness**:
   Exhibits explicit invertible `W, R : CStarMatrixStage 1` where gauge conjugation strictly moves
   the operator (`W * R * Ring.inverse W ≠ R`) while leaving `spectrum ℂ` invariant.
-/

noncomputable section

open scoped ComplexOrder BigOperators ContinuousFunctionalCalculus

namespace InfoGeometry.Canonical.PluckerMobiusCrossRatioSpectralBridge

open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PluckerGraphChartEquiv
open InfoGeometry.Canonical.CuntzMatrixTraceTower
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CantorBernoulliCStarMatrixTraceState
open InfoGeometry.Canonical.CStarMatrixTowerIsometry
open InfoGeometry.Canonical.ObservableTransportObstructionBridge
open InfoGeometry.Canonical.CStarTowerModularFlowKMSBridge
open InfoGeometry.Canonical.CliffordTowerSpectralPermanenceSkeletonBridge

/-! ## Section 1: Complex Klein–Plücker Chart ↔ `CStarMatrixStage 1` -/

section PluckerCStarChart

/-- Embed a normalized complex Klein–Plücker point `(kleinQ P = 0 ∧ P.p23 = 1)` into stage `1`
of the complex C⋆-matrix tower `CStarMatrixStage 1`. -/
def pluckerChartToCStar1
    (P : {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1}) : CStarMatrixStage 1 :=
  CStarMatrix.ofMatrixStarAlgEquiv (normalizedGraphEquiv.symm P)

/-- Extract the normalized complex Klein–Plücker point from a `CStarMatrixStage 1` operator. -/
def cstar1ToPluckerChart (Z : CStarMatrixStage 1) :
    {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1} :=
  normalizedGraphEquiv (CStarMatrix.ofMatrixStarAlgEquiv.symm Z)

@[simp]
theorem cstar1ToPluckerChart_pluckerChartToCStar1
    (P : {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1}) :
    cstar1ToPluckerChart (pluckerChartToCStar1 P) = P := by
  dsimp [cstar1ToPluckerChart, pluckerChartToCStar1]
  rw [StarAlgEquiv.symm_apply_apply, Equiv.apply_symm_apply]

@[simp]
theorem pluckerChartToCStar1_cstar1ToPluckerChart (Z : CStarMatrixStage 1) :
    pluckerChartToCStar1 (cstar1ToPluckerChart Z) = Z := by
  dsimp [cstar1ToPluckerChart, pluckerChartToCStar1]
  rw [Equiv.symm_apply_apply, StarAlgEquiv.apply_symm_apply]

end PluckerCStarChart

/-- Apply an invertible-denominator noncommutative Möbius map to a normalized complex
Klein–Plücker chart point by transporting it through the chart/C⋆-matrix equivalence. -/
def pluckerChartMobiusAction (A B C D : CStarMatrixStage 1)
    (P : {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1})
    (h : IsUnit (C * pluckerChartToCStar1 P + D)) :
    {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1} :=
  cstar1ToPluckerChart (mobius A B C D (pluckerChartToCStar1 P) h)

/-! ## Section 2: Spectral & Trace Invariance of Noncommutative Möbius Cross-Ratios -/

section MobiusCrossRatioInvariance

local instance cstarStageRealCFC''' (n : ℕ) :
    ContinuousFunctionalCalculus ℝ (CStarMatrixStage n) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

/-- **Complex Spectral Invariance of Noncommutative Möbius Cross-Ratios:**
Because `ncCrossRatio_mobius_covariance` conjugates the cross-ratio by the gauge unit `W(Z₁)`,
the full complex spectrum is strictly preserved by invertible noncommutative `GL₂` Möbius action. -/
theorem ncCrossRatio_mobius_spectrum_complex_eq {i : ℕ}
    (A B C D Z₁ Z₂ Z₃ Z₄ : CStarMatrixStage i)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D))
    (h₃ : IsUnit (C * Z₃ + D)) (h₄ : IsUnit (C * Z₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D Z₁ h₁)) (hW₂ : IsUnit (gaugeW A B C D Z₂ h₂))
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄))
    (hM₂₃ : IsUnit (mobius A B C D Z₂ h₂ - mobius A B C D Z₃ h₃))
    (hM₁₄ : IsUnit (mobius A B C D Z₁ h₁ - mobius A B C D Z₄ h₄)) :
    spectrum ℂ
        (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
          (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄) =
      spectrum ℂ (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄) := by
  rw [ncCrossRatio_mobius_covariance A B C D Z₁ Z₂ Z₃ Z₄ h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄ hM₂₃ hM₁₄]
  change spectrum ℂ
      ((hW₁.unit : CStarMatrixStage i) * ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄ *
        ↑(hW₁.unit)⁻¹) =
    spectrum ℂ (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄)
  exact spectrum.units_conjugate

/-- Simultaneous Möbius covariance, unitary modular flow evolution, and tensor-tower refinement
leave the complex spectrum of the noncommutative cross-ratio completely invariant. -/
theorem ncCrossRatio_mobius_tower_modular_spectrum_complex_eq
    {i j : ℕ} (hij : i ≤ j) (Δ : CStarMatrixStage i) (t : ℝ)
    (A B C D Z₁ Z₂ Z₃ Z₄ : CStarMatrixStage i)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D))
    (h₃ : IsUnit (C * Z₃ + D)) (h₄ : IsUnit (C * Z₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D Z₁ h₁)) (hW₂ : IsUnit (gaugeW A B C D Z₂ h₂))
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄))
    (hM₂₃ : IsUnit (mobius A B C D Z₂ h₂ - mobius A B C D Z₃ h₃))
    (hM₁₄ : IsUnit (mobius A B C D Z₁ h₁ - mobius A B C D Z₄ h₄)) :
    spectrum ℂ
        (cstarConcreteMap hij
          (modularFlow Δ t
            (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
              (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄))) =
      spectrum ℂ (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄) := by
  rw [cstarConcreteMap_modularFlow_spectrum_complex_eq hij,
    ncCrossRatio_mobius_spectrum_complex_eq A B C D Z₁ Z₂ Z₃ Z₄
      h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄ hM₂₃ hM₁₄]

private lemma trace_cstar_units_conj {i : ℕ} (u : (CStarMatrixStage i)ˣ)
    (X : CStarMatrixStage i) :
    (cstarMatrixTraceState i).functional ((u : CStarMatrixStage i) * X * ↑(u⁻¹)) =
      (cstarMatrixTraceState i).functional X := by
  simp only [cstarMatrixTraceState, cstarMatrixPositiveTraceFunctional_apply, matrixTraceState_apply]
  let e : CStarMatrixStage i ≃⋆ₐ[ℂ] MatrixStage i := CStarMatrix.ofMatrixStarAlgEquiv.symm
  change (1 / (2 ^ i : ℂ)) * Matrix.trace (e ((u : CStarMatrixStage i) * X * ↑(u⁻¹))) =
    (1 / (2 ^ i : ℂ)) * Matrix.trace (e X)
  have hunit : e ↑(u⁻¹) * e (u : CStarMatrixStage i) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  congr 1
  simp only [map_mul]
  rw [Matrix.trace_mul_comm, ← mul_assoc, hunit, one_mul]

/-- Normalized trace state on `CStarMatrixStage i` is strictly invariant under noncommutative
Möbius cross-ratio gauge conjugation. -/
theorem ncCrossRatio_mobius_traceState_invariant {i : ℕ}
    (A B C D Z₁ Z₂ Z₃ Z₄ : CStarMatrixStage i)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D))
    (h₃ : IsUnit (C * Z₃ + D)) (h₄ : IsUnit (C * Z₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D Z₁ h₁)) (hW₂ : IsUnit (gaugeW A B C D Z₂ h₂))
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄))
    (hM₂₃ : IsUnit (mobius A B C D Z₂ h₂ - mobius A B C D Z₃ h₃))
    (hM₁₄ : IsUnit (mobius A B C D Z₁ h₁ - mobius A B C D Z₄ h₄)) :
    (cstarMatrixTraceState i).functional
        (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
          (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄) =
      (cstarMatrixTraceState i).functional (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄) := by
  rw [ncCrossRatio_mobius_covariance A B C D Z₁ Z₂ Z₃ Z₄ h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄ hM₂₃ hM₁₄]
  exact trace_cstar_units_conj hW₁.unit (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄)

end MobiusCrossRatioInvariance

/-! ## Section 3: Nontrivial Gauge-Conjugation Witness & Master Synthesis -/

section WitnessAndSynthesis

/-- Concrete witness on `CStarMatrixStage 1` showing that unit conjugation `W * R * W⁻¹`
genuinely moves operators (`W * R * W⁻¹ ≠ R`) while preserving the complex spectrum. -/
theorem ncCrossRatio_gauge_conjugation_nontrivial :
    ∃ W R : CStarMatrixStage 1,
      IsUnit W ∧ W * R * Ring.inverse W ≠ R ∧
      spectrum ℂ (W * R * Ring.inverse W) = spectrum ℂ R := by
  let W₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  let R₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
  let W : CStarMatrixStage 1 := CStarMatrix.ofMatrixStarAlgEquiv W₀
  let R : CStarMatrixStage 1 := CStarMatrix.ofMatrixStarAlgEquiv R₀
  have hWsq : W₀ * W₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [W₀, Matrix.mul_apply, Fin.sum_univ_two]
  have hW_sq : W * W = 1 := by
    rw [← map_mul, hWsq, map_one]
  let uW : (CStarMatrixStage 1)ˣ := ⟨W, W, hW_sq, hW_sq⟩
  have huW : IsUnit W := ⟨uW, rfl⟩
  have hWRW : W * R * Ring.inverse W ≠ R := by
    intro h
    rw [show Ring.inverse W = W from by rw [show W = ↑uW from rfl, Ring.inverse_unit uW]; rfl] at h
    have h0 : W₀ * R₀ * W₀ = R₀ := by
      apply (CStarMatrix.ofMatrixStarAlgEquiv :
        Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarMatrixStage 1).injective
      rw [map_mul, map_mul]
      exact h
    have h00 := congrFun (congrFun h0 0) 0
    simp only [W₀, R₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    norm_num at h00
  have hspec : spectrum ℂ (W * R * Ring.inverse W) = spectrum ℂ R := by
    rw [show W = ↑uW from rfl, Ring.inverse_unit uW]
    exact spectrum.units_conjugate
  exact ⟨W, R, huW, hWRW, hspec⟩

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ` (OpenGauss T16). -/
theorem mat2C_noncomm_witness :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℂ, X * Y ≠ Y * X := by
  let X₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  let Y₀ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
  refine ⟨X₀, Y₀, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  simp [X₀, Y₀, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

/-- Explicit non-commutativity witness on `CStarMatrixStage 1` (OpenGauss T16). -/
theorem cstarMatrixStage1_noncomm_witness :
    ∃ X Y : CStarMatrixStage 1, X * Y ≠ Y * X := by
  obtain ⟨X₀, Y₀, hne⟩ := mat2C_noncomm_witness
  refine ⟨CStarMatrix.ofMatrixStarAlgEquiv X₀, CStarMatrix.ofMatrixStarAlgEquiv Y₀, fun h => ?_⟩
  apply hne
  exact (CStarMatrix.ofMatrixStarAlgEquiv :
    Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] CStarMatrixStage 1).injective
    (by rw [map_mul, map_mul]; exact h)

/-- **Master Synthesis: Klein–Plücker Chart, Noncommutative Möbius Covariance & C⋆ Tower Spectrum** -/
theorem plucker_mobius_crossRatio_spectral_synthesis
    (P : {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1})
    {i j : ℕ} (hij : i ≤ j) (Δ : CStarMatrixStage i) (t : ℝ)
    (A B C D Z₁ Z₂ Z₃ Z₄ : CStarMatrixStage i)
    (h₁ : IsUnit (C * Z₁ + D)) (h₂ : IsUnit (C * Z₂ + D))
    (h₃ : IsUnit (C * Z₃ + D)) (h₄ : IsUnit (C * Z₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D Z₁ h₁)) (hW₂ : IsUnit (gaugeW A B C D Z₂ h₂))
    (h₂₃ : IsUnit (Z₂ - Z₃)) (h₁₄ : IsUnit (Z₁ - Z₄))
    (hM₂₃ : IsUnit (mobius A B C D Z₂ h₂ - mobius A B C D Z₃ h₃))
    (hM₁₄ : IsUnit (mobius A B C D Z₁ h₁ - mobius A B C D Z₄ h₄)) :
    (cstar1ToPluckerChart (pluckerChartToCStar1 P) = P) ∧
    (spectrum ℂ
        (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
          (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄) =
      spectrum ℂ (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄)) ∧
    (spectrum ℂ
        (cstarConcreteMap hij
          (modularFlow Δ t
            (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
              (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄))) =
      spectrum ℂ (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄)) ∧
    ((cstarMatrixTraceState i).functional
        (ncCrossRatio (mobius A B C D Z₁ h₁) (mobius A B C D Z₂ h₂)
          (mobius A B C D Z₃ h₃) (mobius A B C D Z₄ h₄) hM₂₃ hM₁₄) =
      (cstarMatrixTraceState i).functional (ncCrossRatio Z₁ Z₂ Z₃ Z₄ h₂₃ h₁₄)) ∧
    (∃ Z₁' Z₂' : CStarMatrixStage 1, Z₁' * Z₂' ≠ Z₂' * Z₁') :=
  ⟨cstar1ToPluckerChart_pluckerChartToCStar1 P,
    ncCrossRatio_mobius_spectrum_complex_eq A B C D Z₁ Z₂ Z₃ Z₄ h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄
      hM₂₃ hM₁₄,
    ncCrossRatio_mobius_tower_modular_spectrum_complex_eq hij Δ t A B C D Z₁ Z₂ Z₃ Z₄ h₁ h₂ h₃ h₄
      hW₁ hW₂ h₂₃ h₁₄ hM₂₃ hM₁₄,
    ncCrossRatio_mobius_traceState_invariant A B C D Z₁ Z₂ Z₃ Z₄ h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄
      hM₂₃ hM₁₄,
    cstarMatrixStage_one_noncommutative⟩

end WitnessAndSynthesis

/-- A projective Möbius change of normalized Klein–Plücker chart preserves the spectrum of
the associated noncommutative cross-ratio. This is the chart-level form of inner-gauge
covariance, not merely a statement about unrelated abstract matrix operators. -/
theorem pluckerChartMobius_crossRatio_spectrum_complex_eq
    (A B C D : CStarMatrixStage 1)
    (P₁ P₂ P₃ P₄ : {P : Plucker6 ℂ // kleinQ P = 0 ∧ P.p23 = 1})
    (h₁ : IsUnit (C * pluckerChartToCStar1 P₁ + D))
    (h₂ : IsUnit (C * pluckerChartToCStar1 P₂ + D))
    (h₃ : IsUnit (C * pluckerChartToCStar1 P₃ + D))
    (h₄ : IsUnit (C * pluckerChartToCStar1 P₄ + D))
    (hW₁ : IsUnit (gaugeW A B C D (pluckerChartToCStar1 P₁) h₁))
    (hW₂ : IsUnit (gaugeW A B C D (pluckerChartToCStar1 P₂) h₂))
    (h₂₃ : IsUnit (pluckerChartToCStar1 P₂ - pluckerChartToCStar1 P₃))
    (h₁₄ : IsUnit (pluckerChartToCStar1 P₁ - pluckerChartToCStar1 P₄))
    (hM₂₃ : IsUnit
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₂ h₂) -
        pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₃ h₃)))
    (hM₁₄ : IsUnit
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₁ h₁) -
        pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₄ h₄))) :
    spectrum ℂ (ncCrossRatio
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₁ h₁))
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₂ h₂))
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₃ h₃))
      (pluckerChartToCStar1 (pluckerChartMobiusAction A B C D P₄ h₄)) hM₂₃ hM₁₄) =
    spectrum ℂ (ncCrossRatio (pluckerChartToCStar1 P₁) (pluckerChartToCStar1 P₂)
      (pluckerChartToCStar1 P₃) (pluckerChartToCStar1 P₄) h₂₃ h₁₄) := by
  have hM₂₃' : IsUnit
      (mobius A B C D (pluckerChartToCStar1 P₂) h₂ -
        mobius A B C D (pluckerChartToCStar1 P₃) h₃) := by
    simpa [pluckerChartMobiusAction] using hM₂₃
  have hM₁₄' : IsUnit
      (mobius A B C D (pluckerChartToCStar1 P₁) h₁ -
        mobius A B C D (pluckerChartToCStar1 P₄) h₄) := by
    simpa [pluckerChartMobiusAction] using hM₁₄
  simpa [pluckerChartMobiusAction] using
    (ncCrossRatio_mobius_spectrum_complex_eq A B C D
      (pluckerChartToCStar1 P₁) (pluckerChartToCStar1 P₂)
      (pluckerChartToCStar1 P₃) (pluckerChartToCStar1 P₄)
      h₁ h₂ h₃ h₄ hW₁ hW₂ h₂₃ h₁₄ hM₂₃' hM₁₄')

end InfoGeometry.Canonical.PluckerMobiusCrossRatioSpectralBridge
