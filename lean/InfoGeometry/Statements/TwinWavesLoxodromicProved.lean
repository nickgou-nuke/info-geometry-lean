/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.TwinWavesLoxodromicStatement
import InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge

/-!
# Verified Bridge: Twin-Waves Krein Pairing & Metriplectic / `SL(2, ℂ)` Loxodromic Modes
-/

namespace InfoGeometry.Statements

open InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicBridge

theorem twin_waves_loxodromic_proved : TwinWavesLoxodromicClaim := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ _ η pL pR x y hη_sq hη_sa hsum hLR hRL hswap
    refine ⟨fun hx => ?_, ?_⟩
    · exact chiral_sheet_krein_null_left η pL pR x hη_sq hRL hswap hx
    · exact twin_wave_krein_decomp η pL pR x y hη_sq hη_sa hsum hLR hRL hswap
  · intro A _ _ a b hre hb
    exact twin_wave_upsilon_eq_one_sub_four_BstarB hre hb
  · intro A _ R H_skew S hR_sq
    exact loxodromicTangent_tangent R H_skew S hR_sq
  · intro χ θ vPlus vMinus vPerp
    exact ⟨loxCartan_det χ θ, loxCartan_conj_action χ θ vPlus vMinus vPerp⟩

end InfoGeometry.Statements
