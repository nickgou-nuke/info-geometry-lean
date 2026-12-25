/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.ChiralPlabic.Exterior16

/-! # Hodge star on the exterior mask basis -/
noncomputable section
namespace InfoGeometry.ChiralPlabic.Exterior16
set_option maxHeartbeats 400000
def maskComp (b : Mask4) : Mask4 :=
  (!b.1, !b.2.1, !b.2.2.1, !b.2.2.2)

def hodgeInversions (b : Mask4) : ℕ :=
  (if b.2.1 && !b.1 then 1 else 0) +
    (if b.2.2.1 && !b.1 then 1 else 0) +
    (if b.2.2.1 && !b.2.1 then 1 else 0) +
    (if b.2.2.2 && !b.1 then 1 else 0) +
    (if b.2.2.2 && !b.2.1 then 1 else 0) +
    (if b.2.2.2 && !b.2.2.1 then 1 else 0)

def hodgeSign (b : Mask4) : ℝ :=
  (-1 : ℝ) ^ hodgeInversions b

def hodgeStar4 : Ext4R →ₗ[ℝ] Ext4R where
  toFun ω b := hodgeSign (maskComp b) * ω (maskComp b)
  map_add' ω₁ ω₂ := by ext b; simp [mul_add]
  map_smul' r ω := by ext b; simp; ring

def IsPureGrade (k : ℕ) (ω : Ext4R) : Prop :=
  ∀ b : Mask4, maskGrade b ≠ k → ω b = 0

theorem hodgeStar4_reverses_grade {k : ℕ} (hk : k ≤ 4) {ω : Ext4R}
    (hω : IsPureGrade k ω) :
    IsPureGrade (4 - k) (hodgeStar4 ω) := by
  intro b hb
  change hodgeSign (maskComp b) * ω (maskComp b) = 0
  have hcomp_grade : maskGrade (maskComp b) = 4 - maskGrade b := by
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  have hbound : maskGrade b ≤ 4 := by
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide
  have hne : maskGrade (maskComp b) ≠ k := by
    intro heq
    apply hb
    have hk4 : k ≤ 4 := hk
    omega
  rw [hω (maskComp b) hne, mul_zero]

theorem hodgeStar4_sq_on_grade {k : ℕ} {ω : Ext4R} (hω : IsPureGrade k ω) :
    hodgeStar4 (hodgeStar4 ω) = ((-1 : ℝ) ^ (k * (4 - k))) • ω := by
  ext b
  by_cases hgk : maskGrade b = k
  · subst hgk
    change hodgeSign (maskComp b) * (hodgeSign (maskComp (maskComp b)) *
        ω (maskComp (maskComp b))) =
      (-1 : ℝ) ^ (maskGrade b * (4 - maskGrade b)) * ω b
    rcases b with ⟨b0, b1, b2, b3⟩
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      simp [maskComp, hodgeSign, hodgeInversions, maskGrade] <;> norm_num <;> ring
  · have h1 : ω b = 0 := hω b hgk
    have hcomp2 : maskComp (maskComp b) = b := by
      rcases b with ⟨b0, b1, b2, b3⟩
      cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
    change hodgeSign (maskComp b) * (hodgeSign (maskComp (maskComp b)) *
        ω (maskComp (maskComp b))) =
      (-1 : ℝ) ^ (k * (4 - k)) * ω b
    rw [hcomp2, h1, mul_zero, mul_zero, mul_zero]

def bivectorEmbed (p01 p02 p03 p12 p13 p23 : ℝ) : Ext4R
  | (true, true, false, false) => p01
  | (true, false, true, false) => p02
  | (true, false, false, true) => p03
  | (false, true, true, false) => p12
  | (false, true, false, true) => p13
  | (false, false, true, true) => p23
  | _ => 0

def kleinQReal (p01 p02 p03 p12 p13 p23 : ℝ) : ℝ :=
  p01 * p23 - p02 * p13 + p03 * p12

def vol4Form : Ext4R :=
  fun b => if b = (true, true, true, true) then 1 else 0

theorem bivector_wedge_self_eq_two_kleinQ_vol4 (p01 p02 p03 p12 p13 p23 : ℝ) :
    let p := bivectorEmbed p01 p02 p03 p12 p13 p23
    p01 • (extWedge 0 (extWedge 1 p)) +
      p02 • (extWedge 0 (extWedge 2 p)) +
      p03 • (extWedge 0 (extWedge 3 p)) +
      p12 • (extWedge 1 (extWedge 2 p)) +
      p13 • (extWedge 1 (extWedge 3 p)) +
      p23 • (extWedge 2 (extWedge 3 p)) =
      (2 * kleinQReal p01 p02 p03 p12 p13 p23) • vol4Form := by
  intro p
  ext ⟨b0, b1, b2, b3⟩
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp [extWedge, p, bivectorEmbed, vol4Form, kleinQReal] <;>
    ring

end InfoGeometry.ChiralPlabic.Exterior16
