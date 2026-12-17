/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Statements.IwasawaDeWittPoincareStatement
import InfoGeometry.OperatorAlgebra.IwasawaKANPositiveConeDeWitt

/-!
# Verified Bridge: Global Iwasawa `KAN` Cone & DeWitt–Poincaré `ℍ³` Metric
-/

namespace InfoGeometry.Statements

open InfoGeometry.OperatorAlgebra.IwasawaKANPositiveConeDeWitt

theorem iwasawa_dewitt_poincare_proved : IwasawaDeWittPoincareClaim := by
  intro φ χ dφ dχ ζ dζ
  refine ⟨?_, ?_, ?_⟩
  · simpa [kanCone2, kanN2, kanA2] using kanCone2_det φ χ ζ
  · simpa [kanPullbackY2] using kanPullbackY2_trace χ dφ dχ dζ
  · simpa [kanPullbackY2] using kanPullbackY2_poincare_dewitt χ dφ dχ dζ

end InfoGeometry.Statements
