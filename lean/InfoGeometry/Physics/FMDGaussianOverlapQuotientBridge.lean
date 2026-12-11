/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Authors
-/
import Mathlib
import InfoGeometry.Physics.FMDGaussianL2Overlap
import InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
import InfoGeometry.Physics.NuclearOverlapQuotientRangeBridge
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false

/-!
# Concrete FMD packet overlap quotient

This file instantiates the existing overlap-radical quotient/range
equivalence with the finite coefficient-to-wavefunction map of normalized FMD
Gaussian packets. Coefficients are regarded as a real Hilbert space, and the
range is taken in the actual complex `L²` carrier with its restricted real
inner product. This is a linear configuration map, not a *-algebra
representation or a GNS identification.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearFMDGaussianCoordinates

open MeasureTheory
open InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
open InfoGeometry.Physics.NuclearOverlapQuotientRangeBridge

local notation "Position" => (Fin 3 → ℝ)
local notation "FMDGaussianCoefficientSpace" n:arg => EuclideanSpace ℂ (Fin n)

/-- Linear synthesis of a finite packet family from complex coefficients. -/
def fmdGaussianPacketSynthesisLinearMap (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position) (ha : ∀ i, 0 < (a i).re) :
    FMDGaussianCoefficientSpace n →ₗ[ℂ]
      Position →₂[(volume : Measure Position)] ℂ where
  toFun c := ∑ i : Fin n, c i •
    fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i)
  map_add' c d := by
    simp only [WithLp.ofLp_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' z c := by
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The finite-dimensional synthesis map is continuous in the complex norm. -/
def fmdGaussianPacketSynthesisCLM (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position) (ha : ∀ i, 0 < (a i).re) :
    FMDGaussianCoefficientSpace n →L[ℂ]
      Position →₂[(volume : Measure Position)] ℂ :=
  LinearMap.toContinuousLinearMap (fmdGaussianPacketSynthesisLinearMap n a r k ha)

/-- The same packet synthesis map, viewed over the real scalars, matching the
real overlap quotient owner while retaining the complex-valued wavefunctions. -/
def fmdGaussianPacketSynthesisRealCLM (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position) (ha : ∀ i, 0 < (a i).re) :
    FMDGaussianCoefficientSpace n →L[ℝ]
      Position →₂[(volume : Measure Position)] ℂ :=
  (fmdGaussianPacketSynthesisCLM n a r k ha).restrictScalars ℝ

@[simp]
theorem fmdGaussianPacketSynthesisRealCLM_apply (n : ℕ) (a : Fin n → ℂ)
    (r k : Fin n → Position) (ha : ∀ i, 0 < (a i).re)
    (c : FMDGaussianCoefficientSpace n) :
    fmdGaussianPacketSynthesisRealCLM n a r k ha c =
      ∑ i : Fin n, c i • fmdGaussianWavefunctionL2 (a i) (r i) (k i) (ha i) := rfl

/-- The existing overlap quotient theorem, instantiated on the actual finite
FMD packet synthesis map: its radical quotient is linearly equivalent to the
range of the synthesized wavefunctions. -/
def fmdGaussianPacketOverlapQuotient_equiv_range (n : ℕ)
    (a : Fin n → ℂ) (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re) :
    (FMDGaussianCoefficientSpace n ⧸ LinearMap.ker
      (overlapBilinForm (fmdGaussianPacketSynthesisRealCLM n a r k ha))) ≃ₗ[ℝ]
      LinearMap.range (fmdGaussianPacketSynthesisRealCLM n a r k ha).toLinearMap := by
  exact overlapQuotientRangeEquiv
    (fmdGaussianPacketSynthesisRealCLM n a r k ha)

/-- The concrete FMD quotient/range equivalence preserves the positive inner
product supplied by the existing overlap quotient construction. -/
theorem fmdGaussianPacketOverlapQuotient_preserves_inner (n : ℕ)
    (a : Fin n → ℂ) (r k : Fin n → Position)
    (ha : ∀ i, 0 < (a i).re)
    (x y : FMDGaussianCoefficientSpace n ⧸ LinearMap.ker
      (overlapBilinForm (fmdGaussianPacketSynthesisRealCLM n a r k ha))) :
    (overlapQuotientInnerProductCore
        (fmdGaussianPacketSynthesisRealCLM n a r k ha)).inner x y =
      inner ℝ
        ((fmdGaussianPacketOverlapQuotient_equiv_range n a r k ha x :
          LinearMap.range (fmdGaussianPacketSynthesisRealCLM n a r k ha).toLinearMap) :
          Position →₂[(volume : Measure Position)] ℂ)
        ((fmdGaussianPacketOverlapQuotient_equiv_range n a r k ha y :
          LinearMap.range (fmdGaussianPacketSynthesisRealCLM n a r k ha).toLinearMap) :
          Position →₂[(volume : Measure Position)] ℂ) := by
  exact overlapQuotientRangeEquiv_preserves_inner
    (fmdGaussianPacketSynthesisRealCLM n a r k ha) x y

end InfoGeometry.Physics.NuclearFMDGaussianCoordinates
