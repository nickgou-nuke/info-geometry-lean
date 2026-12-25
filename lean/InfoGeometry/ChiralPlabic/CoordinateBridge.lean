/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ChiralPlabic.ExteriorHodge
import InfoGeometry.ChiralPlabic.EuclideanKlein

/-! # The common bivector coordinates -/
noncomputable section
namespace InfoGeometry.ChiralPlabic
open Exterior16

def extInner (ω η : Ext4R) : ℝ := ∑ b : Mask4, ω b * η b

def embedBiv (p : Bivector) : Ext4R :=
  bivectorEmbed (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

theorem star_embedBiv (p : Bivector) :
    hodgeStar4 (embedBiv p) = embedBiv (euclideanStar p) := by
  funext ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [hodgeStar4, hodgeSign, hodgeInversions, maskComp, embedBiv,
      bivectorEmbed, euclideanStar] <;> norm_num <;> ring

theorem inner_embedBiv (p q : Bivector) :
    extInner (embedBiv p) (embedBiv q) = bivInner p q := by
  simp only [extInner, Fintype.sum_prod_type, Fintype.sum_bool, embedBiv,
    bivectorEmbed, bivInner, Fin.sum_univ_succ]
  simp only [Fin.sum_univ_zero, add_zero, zero_mul, zero_add]
  change (p 0 * q 0 + (p 1 * q 1 + p 2 * q 2) + (p 3 * q 3 + p 4 * q 4 + p 5 * q 5)) =
    p 0 * q 0 + (p 1 * q 1 + (p 2 * q 2 + (p 3 * q 3 + (p 4 * q 4 + p 5 * q 5))))
  ring

theorem wedge_embedBiv (p : Bivector) :
    (p 0) • (extWedge 0 (extWedge 1 (embedBiv p))) +
    (p 1) • (extWedge 0 (extWedge 2 (embedBiv p))) +
    (p 2) • (extWedge 0 (extWedge 3 (embedBiv p))) +
    (p 3) • (extWedge 1 (extWedge 2 (embedBiv p))) +
    (p 4) • (extWedge 1 (extWedge 3 (embedBiv p))) +
    (p 5) • (extWedge 2 (extWedge 3 (embedBiv p))) =
      (2 * kleinValue p) • vol4Form := by
  exact bivector_wedge_self_eq_two_kleinQ_vol4 (p 0) (p 1) (p 2) (p 3) (p 4) (p 5)

theorem hodge_is_not_parity :
    hodgeStar4 ≠ chiralityEnd := by
  intro h
  have he := congrFun (LinearMap.congr_fun h (fun b => if b = (false, false, false, false) then 1 else 0))
    (true, true, true, true)
  norm_num [hodgeStar4, hodgeSign, hodgeInversions, maskComp, chiralityEnd] at he

end InfoGeometry.ChiralPlabic
