/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Canonical.SouriauMetriplecticAttentionCasimirPoset
import InfoGeometry.OperatorAlgebra.CuntzComplexStarGNSQuotient
set_option autoImplicit false

/-!
# Morrison bracket in the positive complex Cuntz GNS quotient

For the repository's normalized positive family on the corrected complex Cuntz
algebra, the Morrison bracket is the descended GNS pairing of the two
commutator classes. Its diagonal is therefore positive semidefinite, and its
kernel is exactly the state-radical null class. This statement concerns the
algebraic quotient; it does not assert a Hilbert completion or a theorem for
arbitrary positive states.
-/

noncomputable section

namespace InfoGeometry.Canonical.MorrisonCuntzGNSBridge

open InfoGeometry.Physics.ComplexStarCuntzRedesign
open InfoGeometry.OperatorAlgebra.CuntzComplexStarProductFunctional
open Archetype_II_GNS_Radical
open SouriauMetriplecticAttentionCasimirPoset
open scoped ComplexOrder

variable (q : Fin 2 → ℝ) (hq : q 0 + q 1 = 1)
  (hpos : ∀ i, 0 ≤ q i)

local notation "A" => ComplexStarCuntzAlg Bool

/-- The Morrison bilinear agrees with the actual complex pairing descended
to the native quotient by the positive state's GNS radical. -/
theorem morrisonMetricBracket_eq_gnsPairing
    {K a b : A} (hK : star K = K) (ha : star a = a) :
    morrisonMetricBracket (quotientProductFunctional q hq).toAddMonoidHom K a b =
      quotientProductPairingDescended q hq
        (Submodule.Quotient.mk (comm K a))
        (Submodule.Quotient.mk (comm K b)) := by
  rw [morrisonMetricBracket_eq_star_comm_pairing
    (quotientProductFunctional q hq).toAddMonoidHom hK ha]
  rfl

/-- The diagonal Morrison bracket is nonnegative for this positive state.
The statement remains semidefinite because the state radical can be nontrivial. -/
theorem morrisonMetricBracket_nonneg
    (q : Fin 2 → ℝ) (hq : q 0 + q 1 = 1) (hpos : ∀ i, 0 ≤ q i)
    {K a : A} (hK : star K = K) (ha : star a = a) :
    0 ≤ morrisonMetricBracket (quotientProductFunctional q hq).toAddMonoidHom K a a := by
  rw [morrisonMetricBracket_eq_gnsPairing q hq hK ha]
  exact quotientProductPairingDescended_nonneg q hq hpos
    (Submodule.Quotient.mk (comm K a))

/-- Vanishing of the diagonal Morrison form means precisely that the
commutator direction is null in the positive state's GNS quotient. -/
theorem morrisonMetricBracket_eq_zero_iff_gnsClass_eq_zero
    (q : Fin 2 → ℝ) (hq : q 0 + q 1 = 1) (hpos : ∀ i, 0 ≤ q i)
    {K a : A} (hK : star K = K) (ha : star a = a) :
    morrisonMetricBracket (quotientProductFunctional q hq).toAddMonoidHom K a a = 0 ↔
      (Submodule.Quotient.mk (comm K a) :
        A ⧸ gnsRadical (quotientProductFunctional q hq)) = 0 := by
  rw [morrisonMetricBracket_eq_gnsPairing q hq hK ha]
  exact quotientProductPairingDescended_eq_zero_iff q hq hpos _

end InfoGeometry.Canonical.MorrisonCuntzGNSBridge

end
