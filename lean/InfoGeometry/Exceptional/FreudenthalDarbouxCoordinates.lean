/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Exceptional.FreudenthalChargeLinear

set_option autoImplicit false

/-!
# Split Darboux coordinates on the Freudenthal charge carrier

The existing coordinates `Q = (α, β, x, y)` split into the two halves
`(α,x)` and `(β,y)`. The stored trace pairing combines with scalar
multiplication to give a biadditive pairing between these halves, and its
antisymmetrization is exactly the existing Freudenthal symplectic form.
-/

namespace InfoGeometry.Exceptional.Freudenthal

variable {J : Type*} [AddCommGroup J] [Module ℝ J]

/-- Positive/primal half of the existing Freudenthal charge coordinates. -/
def freudenthalPrimalCoordinates (Q : FreudenthalCharge J) : ℝ × J :=
  (Q.alpha, Q.x)

/-- Negative/dual half of the existing Freudenthal charge coordinates. -/
def freudenthalDualCoordinates (Q : FreudenthalCharge J) : ℝ × J :=
  (Q.beta, Q.y)

/-- Pack the primal and dual coordinate halves into a product carrier. -/
def freudenthalDarbouxCoordinates (Q : FreudenthalCharge J) :
    (ℝ × J) × (ℝ × J) :=
  (freudenthalPrimalCoordinates Q, freudenthalDualCoordinates Q)

/-- Reconstruct the native charge from its primal and dual halves. -/
def freudenthalOfDarbouxCoordinates (z : (ℝ × J) × (ℝ × J)) :
    FreudenthalCharge J :=
  { alpha := z.1.1
    beta := z.2.1
    x := z.1.2
    y := z.2.2 }

/-- The native Freudenthal charge carrier is additively equivalent to the two
primal/dual halves; no dimension count or quotient identification is assumed. -/
def freudenthalDarbouxEquiv :
    FreudenthalCharge J ≃+ ((ℝ × J) × (ℝ × J)) where
  toFun := freudenthalDarbouxCoordinates
  invFun := freudenthalOfDarbouxCoordinates
  left_inv Q := by cases Q; rfl
  right_inv z := by rcases z with ⟨⟨a, x⟩, ⟨b, y⟩⟩; rfl
  map_add' Q Q' := by cases Q; cases Q'; rfl

/-- Pair the primal half with the dual half by the scalar product plus the
stored Jordan trace pairing. -/
def freudenthalDarbouxPair (D : CubicJordanDatum J) :
    (ℝ × J) →+ (ℝ × J) →+ ℝ where
  toFun p :=
    { toFun := fun q => p.1 * q.1 + D.traceBilin p.2 q.2
      map_zero' := by simp
      map_add' := by
        intro q r
        change p.1 * (q.1 + r.1) + D.traceBilin p.2 (q.2 + r.2) = _
        rw [mul_add, map_add]
        ring }
  map_zero' := by
    ext q
    simp
  map_add' := by
    intro p p'
    ext q
    change (p.1 + p'.1) * q.1 + D.traceBilin (p.2 + p'.2) q.2 =
      (p.1 * q.1 + D.traceBilin p.2 q.2) +
        (p'.1 * q.1 + D.traceBilin p'.2 q.2)
    rw [add_mul, map_add, LinearMap.add_apply]
    ring

/-- The native Freudenthal symplectic form is exactly the antisymmetrization
of the split Darboux pairing on its primal and dual coordinates. -/
theorem symplecticForm_eq_darboux_antisymmetrization
    (D : CubicJordanDatum J) (Q Q' : FreudenthalCharge J) :
    FreudenthalCharge.symplecticForm D Q Q' =
      freudenthalDarbouxPair D (freudenthalPrimalCoordinates Q)
          (freudenthalDualCoordinates Q') -
        freudenthalDarbouxPair D (freudenthalPrimalCoordinates Q')
          (freudenthalDualCoordinates Q) := by
  dsimp [FreudenthalCharge.symplecticForm, freudenthalDarbouxPair,
    freudenthalPrimalCoordinates, freudenthalDualCoordinates]
  rw [D.trace_comm Q.y Q'.x]
  ring

end InfoGeometry.Exceptional.Freudenthal
