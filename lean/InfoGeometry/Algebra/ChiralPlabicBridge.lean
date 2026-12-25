/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.ChiralDiracHodge
import InfoGeometry.Algebra.TwistedPlabic

/-!
# Hodge balance and the Plücker relation

The coordinate identification below connects the Euclidean exterior model
with the six Plücker coordinates. No network or physical symmetry is assumed.
-/

namespace ChiralDiracHodgePlabicBridge

def pluckerAsBivector (p : Plucker6 ℝ) : Ext4R :=
  bivectorEmbed p.p01 p.p02 p.p03 p.p12 p.p13 p.p23

theorem hodge_balance_iff_plucker (p : Plucker6 ℝ) :
    extInner (bivectorSelfDual (pluckerAsBivector p))
      (bivectorSelfDual (pluckerAsBivector p)) =
      extInner (bivectorAntiSelfDual (pluckerAsBivector p))
        (bivectorAntiSelfDual (pluckerAsBivector p)) ↔ pluckerKlein p = 0 := by
  have h := (bivector_wignerSU4_hodge_klein
    p.p01 p.p02 p.p03 p.p12 p.p13 p.p23).2.2.2.2.2.2
  change _ - _ = 2 * pluckerKlein p at h
  unfold pluckerAsBivector
  constructor <;> intro he
  · rw [he, sub_self] at h
    linarith
  · rw [he, mul_zero] at h
    linarith

theorem twisted_hodge_balance_iff (p : Plucker6 ℝ) {ε : ℝ} (hε : ε ^ 2 = 1) :
    pluckerKlein (twistedCyclicShift ε p) = 0 ↔
      extInner (bivectorSelfDual (pluckerAsBivector p))
        (bivectorSelfDual (pluckerAsBivector p)) =
      extInner (bivectorAntiSelfDual (pluckerAsBivector p))
        (bivectorAntiSelfDual (pluckerAsBivector p)) := by
  have hne : ε ≠ 0 := by
    intro he
    simp [he] at hε
  rw [(twisted_plucker_exchange_and_cyclicTwist_involution hε p).1,
    mul_eq_zero, or_iff_right hne, hodge_balance_iff_plucker]

end ChiralDiracHodgePlabicBridge
