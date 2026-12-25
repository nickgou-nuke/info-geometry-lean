/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin1
import InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin2
import InfoGeometry.Canonical.KillingKostantCubic.UniversalAndCubicDirac

/-!
# Killing–Kostant Clifford Spin Embedding, Low-Dimensional Spin Coincidences, and Kostant's Cubic Dirac Operator

Umbrella re-export module for the modularized `KillingKostantCubic` family:

1. [`InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin1`](InfoGeometry/Canonical/KillingKostantCubic/LowDimSpin1.lean):
   Cross-owner `sl₂(ℝ)` / Harish-Chandra Casimir bridge and the first three low-dimensional Cartan
   spin Lie-algebra coincidences (`sl(2, ℝ) ≅ so(2, 1)`, `sl(2, ℂ) ≅ so(3, 1)`,
   `sp(4, ℝ) ≅ so(3, 2)`).
2. [`InfoGeometry.Canonical.KillingKostantCubic.LowDimSpin2`](InfoGeometry/Canonical/KillingKostantCubic/LowDimSpin2.lean):
   The remaining two low-dimensional Cartan spin coincidences (`sl(4, ℝ) ≅ so(3, 3)`,
   `su(2, 2) ≅ so(4, 2)`) and the Clifford bivector / `ClPQ 4 4` / `ClPQ 5 5` / `CuntzO2` tower.
3. [`InfoGeometry.Canonical.KillingKostantCubic.UniversalAndCubicDirac`](InfoGeometry/Canonical/KillingKostantCubic/UniversalAndCubicDirac.lean):
   Universal Killing–Kostant Clifford spin embedding, `spinGroup` invariance, Cartan
   orthogonality `κ(k, p) = 0`, Kostant's cubic Dirac square formula, and the
   `(sl(2, ℝ), so(2))` Parthasarathy–Kostant identity.

All declarations live in `namespace InfoGeometry.Canonical.KillingKostantCubicDiracSpinBridge`, so
downstream modules importing this file receive the complete API unchanged.
-/
