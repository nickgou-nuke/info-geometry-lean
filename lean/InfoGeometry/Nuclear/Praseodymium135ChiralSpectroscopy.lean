/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Source-backed transition data for the proposed chiral partner bands in ¹³⁵Pr

This module records the three lowest interband transitions in Table I of
Sensharma et al., *Evolution of chirality from transverse wobbling in ¹³⁵Pr*,
arXiv:2403.10749v2 (2026), published as Phys. Rev. C 113, 024313 (2026),
doi:10.1103/3g4p-ncjn. Energies, spins, mixing ratios, and transition-strength
ratios below are exact rational encodings of the printed decimal values.

The theorems check arithmetic and spin/parity relations in those rows. They do
not derive the measured quantities, prove a nuclear Hamiltonian, or infer
chirality from the table. The parity labels in the table are explicitly
tentative because polarization measurements were unavailable. The quoted
uncertainties are purely statistical, as stated in the Table I caption.
-/

namespace InfoGeometry.Nuclear.Praseodymium135

/-- A tabulated connecting γ transition between the two dipole bands, encoded as a
tuple `(gammaEnergy_keV, gammaEnergyUncertainty_keV, initialSpinTwice, finalSpinTwice,
adoptedInitialParityNegative, adoptedFinalParityNegative, mixingRatio,
mixingRatioUncertainty, bM1DeltaI1_over_bE2DeltaI2, bM1DeltaI1_over_bE2DeltaI2Uncertainty)`.
Spins are stored as twice-spin integers so half-integral spins remain exact. -/
local notation "ConnectingTransition" =>
  ℚ × ℚ × ℕ × ℕ × Bool × Bool × ℚ × ℚ × ℚ × ℚ

/-- Table I's 642.2(6) keV interband transition, `39/2⁻ → 37/2⁻`. -/
def connecting642 : ConnectingTransition :=
  (6422 / 10, 6 / 10, 39, 37, true, true, -10 / 100, 6 / 100, 8 / 10, 2 / 10)

/-- Table I's 572.9(6) keV interband transition, `41/2⁻ → 39/2⁻`. -/
def connecting573 : ConnectingTransition :=
  (5729 / 10, 6 / 10, 41, 39, true, true, -15 / 100, 3 / 100, 8 / 10, 1 / 10)

/-- Table I's 476.9(6) keV interband transition, `43/2⁻ → 41/2⁻`. -/
def connecting477 : ConnectingTransition :=
  (4769 / 10, 6 / 10, 43, 41, true, true, -11 / 100, 2 / 100, 14 / 10, 5 / 10)

/-- The first three connecting transitions singled out for angular-distribution
analysis in the paper. -/
def lowestConnectingTransitions : Fin 3 → ConnectingTransition
  | 0 => connecting642
  | 1 => connecting573
  | 2 => connecting477

/-- Each stored connecting transition changes the spin by exactly one unit. -/
theorem lowestConnectingTransitions_spin_step (i : Fin 3) :
    (lowestConnectingTransitions i).2.2.1 =
      (lowestConnectingTransitions i).2.2.2.1 + 2 := by
  fin_cases i <;> norm_num [lowestConnectingTransitions, connecting642,
    connecting573, connecting477]

/-- The tentative adopted parity labels agree in each encoded row. This checks
only the table's assignments; it does not prove the levels' physical parity. -/
theorem lowestConnectingTransitions_sameAdoptedParity (i : Fin 3) :
    (lowestConnectingTransitions i).2.2.2.2.1 =
      (lowestConnectingTransitions i).2.2.2.2.2.1 := by
  fin_cases i <;> rfl

/-- Each selected row stores a negative tentative parity assignment for both
levels. This states the table values themselves, independently of any claim
that the assignments have been experimentally established. -/
theorem lowestConnectingTransitions_adopted_parities_negative (i : Fin 3) :
    (lowestConnectingTransitions i).2.2.2.2.1 = true ∧
      (lowestConnectingTransitions i).2.2.2.2.2.1 = true := by
  fin_cases i <;> constructor <;> rfl

/-- The measured central γ energies of these three connecting transitions are
strictly ordered as printed in Table I. -/
theorem lowestConnectingTransitions_energy_order :
    connecting642.1 > connecting573.1 ∧
      connecting573.1 > connecting477.1 := by
  norm_num [connecting642, connecting573, connecting477]

/-- For the three rows, the quoted symmetric uncertainty interval for the
mixing ratio lies strictly between `-1` and `1`. This is a rational-data bound;
the physical multipolarity interpretation remains the paper's. -/
theorem lowestConnectingTransitions_mixingRatio_interval (i : Fin 3) :
    -1 < (lowestConnectingTransitions i).2.2.2.2.2.2.1 -
        (lowestConnectingTransitions i).2.2.2.2.2.2.2.1 ∧
      (lowestConnectingTransitions i).2.2.2.2.2.2.1 +
          (lowestConnectingTransitions i).2.2.2.2.2.2.2.1 < 1 := by
  fin_cases i <;> norm_num [lowestConnectingTransitions, connecting642,
    connecting573, connecting477]

/-- The lower endpoints of the three quoted `B(M1; ΔI=1)/B(E2; ΔI=2)`
uncertainty intervals are positive. -/
theorem lowestConnectingTransitions_strengthRatio_lower_positive (i : Fin 3) :
    0 < (lowestConnectingTransitions i).2.2.2.2.2.2.2.2.1 -
      (lowestConnectingTransitions i).2.2.2.2.2.2.2.2.2 := by
  fin_cases i <;> norm_num [lowestConnectingTransitions, connecting642,
    connecting573, connecting477]

end InfoGeometry.Nuclear.Praseodymium135
