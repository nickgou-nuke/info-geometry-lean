/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
import InfoGeometry.Canonical.CuntzMatrixZeroHamiltonianGibbs
set_option autoImplicit false

/-!
# Finite Gibbs/KMS readout of the Majorana and horizon projectors

On the four-dimensional stage, the zero-Hamiltonian Gibbs functional is the
normalized matrix trace for every inverse temperature.  The compatible traces
descend to the algebraic filtered colimit, where cyclicity gives the tracial
KMS boundary identity for trivial dynamics.  The Majorana/Cuntz projector and
the horizon projector P0 have the same exact readout there.  This is not a
nontrivial real-time flow, an analytic strip theorem, a vacuum-ground-state
result, or a KMS theorem on the represented C⋆-closure.
-/

noncomputable section

namespace InfoGeometry.Canonical.FiniteMajoranaHorizonGibbsKMS

open InfoGeometry.Canonical.FiniteMatrixGibbsFunctional
open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open InfoGeometry.Canonical.CuntzMatrixAlgebraicStarColimit
open InfoGeometry.Canonical.CuntzMatrixAlgebraicTraceFunctional
open InfoGeometry.Canonical.CuntzMatrixZeroHamiltonianGibbs
open InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
open InfoGeometry.MajoranaKMSState
open InfoGeometry.MajoranaTensorBridge
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-- The four-dimensional stage-2 Hamiltonian used for the finite tracial KMS
comparison. -/
def horizonMajoranaHamiltonian : MatrixStage 2 := 0

theorem horizonMajoranaHamiltonian_isHermitian :
    horizonMajoranaHamiltonian.IsHermitian := by
  simp [horizonMajoranaHamiltonian]

/-- The zero-seed Gibbs functional, with its finite matrix carrier explicit. -/
def horizonMajoranaGibbsFunctional (β : ℝ) :
    MatrixStage 2 →ₗ[ℂ] ℂ :=
  gibbsFunctional horizonMajoranaHamiltonian
    horizonMajoranaHamiltonian_isHermitian β

/-- Normalization and positivity of the finite Gibbs functional, so it is an
actual finite-dimensional state functional. -/
theorem horizonMajoranaGibbsFunctional_stateLaws (β : ℝ) :
    horizonMajoranaGibbsFunctional β 1 = 1 ∧
      ∀ X : MatrixStage 2,
        0 ≤ (horizonMajoranaGibbsFunctional β (star X * X)).re := by
  constructor
  · exact gibbsFunctional_one horizonMajoranaHamiltonian
      horizonMajoranaHamiltonian_isHermitian β
  · intro X
    exact gibbsFunctional_positive horizonMajoranaHamiltonian
      horizonMajoranaHamiltonian_isHermitian β X

/-- The finite functional obeys the genuine algebraic Gibbs/KMS boundary
identity at every inverse temperature. -/
theorem horizonMajoranaGibbsFunctional_kms (β : ℝ)
    (X Y : MatrixStage 2) :
    horizonMajoranaGibbsFunctional β (X * Y) =
      horizonMajoranaGibbsFunctional β
        (Y * gibbsImaginaryTimeAlgEquiv horizonMajoranaHamiltonian
          horizonMajoranaHamiltonian_isHermitian β X) := by
  exact gibbsFunctional_kms horizonMajoranaHamiltonian
    horizonMajoranaHamiltonian_isHermitian β X Y

/-- At every inverse temperature, the stage Gibbs functional is the normalized
matrix trace. -/
theorem horizonMajoranaGibbsFunctional_eq_trace (β : ℝ) :
    horizonMajoranaGibbsFunctional β = matrixTraceFunctional 2 := by
  have hspec : Set.EqOn (expWeight β) (fun _ : ℝ => (1 : ℝ))
      (spectrum ℝ (0 : MatrixStage 2)) := by
    intro r hr
    rw [spectrum.zero_eq, Set.mem_singleton_iff] at hr
    subst hr
    simp [expWeight]
  have hzero : gibbsDensity horizonMajoranaHamiltonian
      horizonMajoranaHamiltonian_isHermitian β = 1 := by
    rw [gibbsDensity, ← horizonMajoranaHamiltonian_isHermitian.cfc_eq,
      horizonMajoranaHamiltonian, cfc_congr hspec, cfc_const_one ℝ 0]
  ext X
  rw [horizonMajoranaGibbsFunctional, gibbsFunctional_apply, hzero]
  norm_num [matrixTraceFunctional_apply]

/-- Complexifications of the two real projectors on the common stage-2
carrier. -/
def majoranaProjectorComplex : MatrixStage 2 :=
  Matrix.map finiteProjector Complex.ofReal

def horizonP0Complex : MatrixStage 2 :=
  Matrix.map P0 Complex.ofReal

/-- The complexified horizon projector has matrix trace 2. -/
theorem horizonP0Complex_trace : Matrix.trace horizonP0Complex = (2 : ℂ) := by
  have hmap (M : Matrix (Fin 4) (Fin 4) ℝ) :
      Matrix.trace (Matrix.map M Complex.ofReal) =
        Complex.ofReal (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag]
  rw [horizonP0Complex, hmap]
  exact congrArg Complex.ofReal projectors_traces.2.2

/-- The finite Gibbs/KMS functional has the same readout on the Majorana and
horizon projectors, at every inverse temperature. -/
theorem horizonMajoranaGibbsFunctional_projector_readout_eq (β : ℝ) :
    horizonMajoranaGibbsFunctional β majoranaProjectorComplex =
      horizonMajoranaGibbsFunctional β horizonP0Complex := by
  rw [horizonMajoranaGibbsFunctional_eq_trace]
  have hmap (M : Matrix (Fin 4) (Fin 4) ℝ) :
      Matrix.trace (Matrix.map M Complex.ofReal) =
        Complex.ofReal (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag]
  have hreal : Matrix.trace finiteProjector = Matrix.trace P0 :=
    trace_finiteProjector_eq_two.trans projectors_traces.2.2.symm
  have htrace : Matrix.trace majoranaProjectorComplex =
      Matrix.trace horizonP0Complex := by
    rw [majoranaProjectorComplex, horizonP0Complex, hmap, hmap]
    exact congrArg Complex.ofReal hreal
  simp only [matrixTraceFunctional_apply]
  rw [htrace]

/-- The filtered finite-stage thermal readout of P0 is exactly one half. -/
theorem horizonMajoranaGibbsFunctional_horizon_readout (β : ℝ) :
    horizonMajoranaGibbsFunctional β horizonP0Complex = (1 / 2 : ℂ) := by
  rw [horizonMajoranaGibbsFunctional_eq_trace, matrixTraceFunctional_apply,
    horizonP0Complex_trace]
  norm_num [matrixTraceFunctional_apply]



/-- The descended algebraic trace is normalized, positive, and cyclic, hence
is an algebraic tracial KMS functional for the identity dynamics. -/
theorem algebraicColimit_traceKMS :
    traceFunctional (1 : Carrier) = 1 ∧
      (∀ x : Carrier, 0 ≤ (traceFunctional (star x * x)).re) ∧
      (∀ x y : Carrier, traceFunctional (x * y) = traceFunctional (y * x)) := by
  exact ⟨traceFunctional_one, traceFunctional_positive, traceFunctional_cyclic⟩

/-- The algebraic filtered-colimit trace reads the horizon P0 projector as
exactly one half. -/
theorem algebraicColimit_horizonP0_readout (_β : ℝ) :
    traceFunctional (stageInjection 2 horizonP0Complex) = (1 / 2 : ℂ) := by
  rw [traceFunctional_stage_eq_zero_gibbs 2 horizonP0Complex,
    zero_gibbs_eq_matrixTraceFunctional 2,
    matrixTraceFunctional_apply, horizonP0Complex_trace]
  norm_num [matrixTraceFunctional_apply]

/-- The same algebraic filtered-colimit trace reads the Majorana projector
as one half, agreeing exactly with its horizon P0 readout. -/
theorem algebraicColimit_majorana_readout (_β : ℝ) :
    traceFunctional (stageInjection 2 majoranaProjectorComplex) = (1 / 2 : ℂ) := by
  rw [traceFunctional_stage_eq_zero_gibbs 2 majoranaProjectorComplex,
    zero_gibbs_eq_matrixTraceFunctional 2]
  have hmap (M : Matrix (Fin 4) (Fin 4) ℝ) :
      Matrix.trace (Matrix.map M Complex.ofReal) =
        Complex.ofReal (Matrix.trace M) := by
    simp [Matrix.trace, Matrix.diag]
  rw [matrixTraceFunctional_apply, majoranaProjectorComplex, hmap,
    trace_finiteProjector_eq_two]
  norm_num [matrixTraceFunctional_apply]

end InfoGeometry.Canonical.FiniteMajoranaHorizonGibbsKMS
