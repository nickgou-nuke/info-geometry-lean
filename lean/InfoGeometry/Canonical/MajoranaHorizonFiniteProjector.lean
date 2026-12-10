/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Recovered.MajoranaKMSState
import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import Mathlib.Tactic
set_option autoImplicit false

/-!
# Finite Majorana projector and the transverse horizon screen

The real `4 × 4` Majorana-style matrices in `MajoranaTensorBridge` define the
idempotent `cuntzGeneratorPlus * cuntzGeneratorMinus`. The horizon owner uses a
different basis and defines `P0` as the transverse projector. This file
constructs the explicit invertible change of basis relating those two
projectors and records their common normalized matrix-trace readout. The exact
rational matrix identities were independently checked in
`scratch/cas/majorana_horizon_projector_change_basis.sage` and its JSON output.

This is a finite-dimensional identification only. It does not identify the
separately supplied Bost--Connes KMS state or prove a KMS state on a filtered
Majorana colimit.
-/

namespace InfoGeometry.Canonical.MajoranaHorizonFiniteProjector

open Matrix
open InfoGeometry.MajoranaTensorBridge
open InfoGeometry.MajoranaKMSState
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow

/-- The change-of-basis matrix whose columns are the two boost-sector and two
horizon-sector vectors, with the horizon screen in middle coordinates. -/
def horizonToMajoranaBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 1, 0, 0;
     0, 0, 1, 1;
     0, 0, -1, 1;
     1, -1, 0, 0]

/-- The explicit inverse change of coordinates from the Majorana basis to the
horizon-adapted coordinates. -/
noncomputable def majoranaToHorizonBasis : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 / 2, 0, 0, 1 / 2;
     1 / 2, 0, 0, -1 / 2;
     0, 1 / 2, -1 / 2, 0;
     0, 1 / 2, 1 / 2, 0]

theorem majoranaToHorizonBasis_mul_horizonToMajoranaBasis :
    majoranaToHorizonBasis * horizonToMajoranaBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem horizonToMajoranaBasis_mul_majoranaToHorizonBasis :
    horizonToMajoranaBasis * majoranaToHorizonBasis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The finite Majorana/Cuntz projection is carried exactly to the transverse
horizon projector by the explicit basis equivalence. -/
theorem finiteProjector_conjugates_to_horizonP0 :
    majoranaToHorizonBasis * finiteProjector * horizonToMajoranaBasis = P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [finiteProjector, cuntzGeneratorPlus, cuntzGeneratorMinus,
      gamma0_maj, gamma2_maj, P0, majoranaToHorizonBasis,
      horizonToMajoranaBasis, Matrix.mul_apply, Fin.sum_univ_four]

/-- The finite Majorana projector and the horizon projector have the same
rank-two trace, hence the same normalized trace in `M₄(ℝ)`. -/
theorem normalizedTrace_finiteProjector_eq_horizonP0 :
    Matrix.trace finiteProjector / 4 = Matrix.trace P0 / 4 := by
  rw [trace_finiteProjector_eq_two, projectors_traces.2.2]

/-- Both rank-two projectors have normalized trace `1/2`. -/
theorem normalizedTrace_horizon_and_majorana_eq_half :
    Matrix.trace finiteProjector / 4 = (1 / 2 : ℝ) ∧
      Matrix.trace P0 / 4 = (1 / 2 : ℝ) := by
  rw [trace_finiteProjector_eq_two, projectors_traces.2.2]
  norm_num

end InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
