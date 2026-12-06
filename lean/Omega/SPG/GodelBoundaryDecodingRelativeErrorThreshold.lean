/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Omega.SPG.ErrorThreshold
import Mathlib.Tactic

set_option autoImplicit false

namespace Omega.SPG

/-- Paper-facing wrapper for exact exponent recovery under the relative error threshold.
    thm:spg-godel-boundary-decoding-relative-error-threshold -/
theorem paper_spg_godel_boundary_decoding_relative_error_threshold (ε pmin : ℝ)
    (exactDecoding : Prop) (hpmin : 1 < pmin)
    (hThreshold : ε < (pmin - 1) / (pmin + 1))
    (hDecode : ε < (pmin - 1) / (pmin + 1) -> exactDecoding) :
    kappa ε < pmin ∧ exactDecoding := by
  have hε_lt_one : ε < 1 := by
    have hpmin1 : 0 < pmin + 1 := by linarith
    have hcut : (pmin - 1) / (pmin + 1) < 1 := by
      rw [div_lt_iff₀ hpmin1]
      linarith
    linarith
  have hkappa : kappa ε < pmin := (kappa_lt_iff_eps_lt hpmin hε_lt_one).2 hThreshold
  exact ⟨hkappa, hDecode hThreshold⟩

end Omega.SPG
