/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.DiracNuclearMatterLightconeStatement
import InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone

/-!
# Verified Bridge: Dirac–Walecka Nuclear Matter & Circular Chiral Lightcone Equivariance
-/

namespace InfoGeometry.Statements

open InfoGeometry.Nuclear.DiracNuclearMatterOperatorZornLightcone
open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge

theorem dirac_nuclear_matter_lightcone_proved : DiracNuclearMatterLightconeClaim := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ π v0 mStar
    exact ⟨chiral_to_dirac_walecka π v0 mStar, chiralWalecka_kinetic_sq π mStar⟩
  · intro A _ π E M S V Dinv
    exact ⟨walecka_denom_effectiveMass_split E M S V,
      fun hE hM hR hL => walecka_exact_spinOrbit_schur π E M S V Dinv hE hM hR hL⟩
  · intro χ θ vPlus vMinus vCirc
    refine ⟨σPlus_sq, σMinus_sq, circular_car_anticomm, ?_⟩
    exact lightconeVec_loxodromic_equivariant χ θ vPlus vMinus vCirc

end InfoGeometry.Statements
