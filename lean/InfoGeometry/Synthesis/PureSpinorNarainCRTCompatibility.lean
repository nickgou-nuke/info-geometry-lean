/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.NarainBitwordLattice
import InfoGeometry.Twistor.ThoulessPureSpinorBruhatLift

/-!
# Integral skew parameters in pure-spinor and Narain constructions

An integral skew `5 × 5` matrix can be used as a common parameter for two
already formalized constructions:

* after coefficient extension `ℤ → ℝ`, it gives a Thouless pure spinor
  satisfying the `OG⁺(5,5)` equations;
* over `ℤ`, it gives a Witt/Narain shear preserving the quadratic form, and
  that equality remains true after reduction to `ZMod m`.

This is a compatibility result for one shared parameter. It does not identify
the pure-spinor variety with the Narain lattice, construct a map from vacua to
lattice vectors, or identify modular reduction with compactification.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.PureSpinorNarainCRTCompatibility

open InfoGeometry.Twistor.ThoulessPureSpinorBruhatLift
open InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
open MathArchetypes.NarainBitwordLattice

/-- Coefficient extension of an integral `5 × 5` matrix to `ℝ`. -/
def realMatrixOfInt (B : Matrix (Fin 5) (Fin 5) ℤ) : Matrix (Fin 5) (Fin 5) ℝ :=
  (Int.castRingHom ℝ).mapMatrix B

/-- Entrywise skewness is preserved by the coefficient extension `ℤ → ℝ`. -/
theorem realMatrixOfInt_isSkew
    (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j, B j i = -B i j) :
    (realMatrixOfInt B).transpose = -realMatrixOfInt B := by
  ext i j
  change (B j i : ℝ) = -(B i j : ℝ)
  exact_mod_cast hB i j

/-- A single integral skew matrix supplies both a real pure-spinor parameter
and an integral Narain shear, with its Witt invariant preserved in every
`ZMod m` channel. The two carriers remain distinct; the theorem records their
compatibility through the shared integral matrix `B`. -/
theorem integral_skew_parameter_pureSpinor_and_Narain_shear
    (B : Matrix (Fin 5) (Fin 5) ℤ)
    (hB : ∀ i j, B j i = -B i j)
    (n w : Fin 5 → ℤ) (m : ℕ) :
    (∀ a : Fin 5,
      pureSpinorPlusEq (thouless5MatrixToSpinor16 (realMatrixOfInt B)) a = 0 ∧
      pureSpinorMinusEq (thouless5MatrixToSpinor16 (realMatrixOfInt B)) a = 0) ∧
    wittQuad (n + B.mulVec w) w = wittQuad n w ∧
    ((wittQuad (n + B.mulVec w) w : ℤ) : ZMod m) =
      ((wittQuad n w : ℤ) : ZMod m) := by
  have hBreal : (realMatrixOfInt B).transpose = -realMatrixOfInt B :=
    realMatrixOfInt_isSkew B hB
  refine ⟨?_, ?_, ?_⟩
  · exact thouless5MatrixToSpinor16_pure_spinor (realMatrixOfInt B) hBreal
  · exact wittQuad_Bshear_int B hB n w
  · exact wittQuad_Bshear_cast m B hB n w

end InfoGeometry.Synthesis.PureSpinorNarainCRTCompatibility
