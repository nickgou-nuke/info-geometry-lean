/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

set_option autoImplicit false

/-!
# Reported QPNM and experimental E3 strength in ¹⁶⁸Er

Soloviev reports that the total octupole strength up to 2.5 MeV is 20
single-particle units in the experimental data and 20.3 single-particle units
in the QPNM calculation ("Description of vibrational states of deformed nuclei
within the quasiparticle-phonon nuclear model," *Fizika* 22 (1990), 19–40,
printed p. 35; https://hrcak.srce.hr/file/480394).

These are exact rational encodings of the two printed central figures. The
arithmetic theorem below compares those reported values; it does not prove the
underlying measurement, reproduce the QPNM calculation, or identify the
repository's finite five-grade compression with the full QPNM.
-/

namespace InfoGeometry.Nuclear.Soloviev168ErStrengthData

/-- Reported experimental total E3 strength up to 2.5 MeV, in s.p.u. -/
def experimentalTotalE3Strength : ℚ := 20

/-- Reported QPNM total E3 strength up to 2.5 MeV, in s.p.u. -/
def qpnmTotalE3Strength : ℚ := 203 / 10

/-- The reported QPNM central value exceeds the reported experimental value
by exactly three tenths of a single-particle unit. -/
theorem reportedE3Strength_difference :
    qpnmTotalE3Strength - experimentalTotalE3Strength = 3 / 10 := by
  norm_num [qpnmTotalE3Strength, experimentalTotalE3Strength]

/-- The two reported central values differ by less than one single-particle
unit. This is a numerical comparison of the paper's figures only. -/
theorem reportedE3Strength_difference_lt_one :
    qpnmTotalE3Strength - experimentalTotalE3Strength < 1 := by
  rw [reportedE3Strength_difference]
  norm_num

/-- The QPNM central value is exactly `203/200` times the experimental
central value, so its relative excess (normalized by the experimental value)
is `3/200`. This is a comparison of the two encoded reported values. -/
theorem reportedE3Strength_relative_excess :
    qpnmTotalE3Strength / experimentalTotalE3Strength - 1 = 3 / 200 := by
  norm_num [qpnmTotalE3Strength, experimentalTotalE3Strength]

end InfoGeometry.Nuclear.Soloviev168ErStrengthData
