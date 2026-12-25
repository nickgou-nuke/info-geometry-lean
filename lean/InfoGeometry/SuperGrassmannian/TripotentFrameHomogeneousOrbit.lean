/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Canonical.IdempotentOrbitContracts
import InfoGeometry.Core.HomogeneousSpaces
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Inner-conjugacy homogeneous orbit of a tripotent frame

For a unital ring `A`, its unit group acts on pairs of orthogonal idempotents by
simultaneous conjugation. For a fixed frame `F`, the orbit is exactly the
homogeneous space `Aˣ / H`, where `H` is the subgroup fixing both projectors.
This is an algebraic orbit statement: it does not assert transitivity on all
frames, a topology or smooth structure, or a supermanifold construction.

The result supplies the group action and isotropy calculation for the existing
`TripotentFrame` carrier. It does not identify a Berezinian Hessian with a
para-Kähler metric or identify a projector expression `R dR` with the group
Maurer--Cartan form.
-/
namespace InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare

variable {A : Type*} [Ring A]

local instance unitAction : MulAction Aˣ A :=
  InfoGeometry.Canonical.IdempotentOrbitContracts.unitConjugation
local instance unitActionSMul : SMul Aˣ A := unitAction.toSMul

@[simp] theorem unitConjugation_add (g : Aˣ) (x y : A) :
    g • (x + y) = g • x + g • y := by
  change (g : A) * (x + y) * (↑(g⁻¹) : A) =
    (g : A) * x * (↑(g⁻¹) : A) + (g : A) * y * (↑(g⁻¹) : A)
  rw [mul_add, add_mul]

@[simp] theorem unitConjugation_sub (g : Aˣ) (x y : A) :
    g • (x - y) = g • x - g • y := by
  change (g : A) * (x - y) * (↑(g⁻¹) : A) =
    (g : A) * x * (↑(g⁻¹) : A) - (g : A) * y * (↑(g⁻¹) : A)
  rw [mul_sub, sub_mul]

theorem unitConjugation_mul (g : Aˣ) (x y : A) :
    g • (x * y) = (g • x) * (g • y) := by
  change (g : A) * (x * y) * (↑(g⁻¹) : A) =
    ((g : A) * x * (↑(g⁻¹) : A)) * ((g : A) * y * (↑(g⁻¹) : A))
  simp [mul_assoc]

theorem unitConjugation_mul_three (g : Aˣ) (x y z : A) :
    (g • x) * (g • y) * (g • z) = g • (x * y * z) := by
  calc
    (g • x) * (g • y) * (g • z) = (g • (x * y)) * (g • z) := by
      rw [← unitConjugation_mul]
    _ = g • ((x * y) * z) := by rw [← unitConjugation_mul]

@[simp] theorem unitConjugation_one (g : Aˣ) :
    g • (1 : A) = 1 := by
  change (g : A) * 1 * (↑(g⁻¹) : A) = 1
  simp

/-- Simultaneous inner conjugation of the two idempotents of a frame. -/
def conjugateFrame (g : Aˣ) (F : TripotentFrame A) : TripotentFrame A where
  Pp := (g : A) * F.Pp * (↑(g⁻¹) : A)
  Pm := (g : A) * F.Pm * (↑(g⁻¹) : A)
  hpp := by simp [mul_assoc, F.hpp]
  hmm := by simp [mul_assoc, F.hmm]
  hpm := by
    have hg : (↑(g⁻¹) : A) * (g : A) = 1 := by simp
    calc
      ((g : A) * F.Pp * (↑(g⁻¹) : A)) * ((g : A) * F.Pm * (↑(g⁻¹) : A)) =
          ((g : A) * F.Pp) * ((↑(g⁻¹) : A) * (g : A)) * (F.Pm * (↑(g⁻¹) : A)) := by
            simp only [mul_assoc]
      _ = ((g : A) * F.Pp) * 1 * (F.Pm * (↑(g⁻¹) : A)) := by rw [hg]
      _ = (g : A) * (F.Pp * F.Pm) * (↑(g⁻¹) : A) := by simp only [mul_assoc, mul_one]
      _ = 0 := by rw [F.hpm]; simp
  hmp := by
    have hg : (↑(g⁻¹) : A) * (g : A) = 1 := by simp
    calc
      ((g : A) * F.Pm * (↑(g⁻¹) : A)) * ((g : A) * F.Pp * (↑(g⁻¹) : A)) =
          ((g : A) * F.Pm) * ((↑(g⁻¹) : A) * (g : A)) * (F.Pp * (↑(g⁻¹) : A)) := by
            simp only [mul_assoc]
      _ = ((g : A) * F.Pm) * 1 * (F.Pp * (↑(g⁻¹) : A)) := by rw [hg]
      _ = (g : A) * (F.Pm * F.Pp) * (↑(g⁻¹) : A) := by simp only [mul_assoc, mul_one]
      _ = 0 := by rw [F.hmp]; simp

private theorem frame_ext {F G : TripotentFrame A}
    (hPp : F.Pp = G.Pp) (hPm : F.Pm = G.Pm) : F = G := by
  cases F
  cases G
  dsimp only at hPp hPm
  subst hPp
  subst hPm
  rfl

/-- The unit group acts on tripotent frames by simultaneous conjugation. -/
@[instance_reducible]
def conjugationAction : MulAction Aˣ (TripotentFrame A) where
  smul := conjugateFrame
  one_smul F := by
    change conjugateFrame 1 F = F
    apply frame_ext
    · simp [conjugateFrame]
    · simp [conjugateFrame]
  mul_smul g h F := by
    change conjugateFrame (g * h) F = conjugateFrame g (conjugateFrame h F)
    apply frame_ext
    · change (↑(g * h) : A) * F.Pp * (↑((g * h)⁻¹) : A) =
        (g : A) * ((h : A) * F.Pp * (↑(h⁻¹) : A)) * (↑(g⁻¹) : A)
      simp [mul_assoc]
    · change (↑(g * h) : A) * F.Pm * (↑((g * h)⁻¹) : A) =
        (g : A) * ((h : A) * F.Pm * (↑(h⁻¹) : A)) * (↑(g⁻¹) : A)
      simp [mul_assoc]

local instance frameAction : MulAction Aˣ (TripotentFrame A) := conjugationAction

@[simp] theorem conjugateFrame_Pp (g : Aˣ) (F : TripotentFrame A) :
    (conjugateFrame g F).Pp = (g : A) * F.Pp * (↑(g⁻¹) : A) := rfl

@[simp] theorem conjugateFrame_Pm (g : Aˣ) (F : TripotentFrame A) :
    (conjugateFrame g F).Pm = (g : A) * F.Pm * (↑(g⁻¹) : A) := rfl

@[simp] theorem conjugateFrame_P0 (g : Aˣ) (F : TripotentFrame A) :
    (conjugateFrame g F).P0 = g • F.P0 := by
  change 1 - g • F.Pp - g • F.Pm = g • (1 - F.Pp - F.Pm)
  rw [unitConjugation_sub, unitConjugation_sub, unitConjugation_one]

@[simp] theorem conjugateFrame_J (g : Aˣ) (F : TripotentFrame A) :
    (conjugateFrame g F).J = g • F.J := by
  change g • F.Pp - g • F.Pm = g • (F.Pp - F.Pm)
  rw [unitConjugation_sub]

/-- Inner conjugation transports the `+2` Peirce component to the corresponding component
of the conjugated frame. -/
theorem conjugateFrame_gradeP2 (g : Aˣ) (F : TripotentFrame A) (X : A) :
    (conjugateFrame g F).gradeP2 (g • X) = g • F.gradeP2 X := by
  change (g • F.Pp) * (g • X) * (g • F.Pm) = g • (F.Pp * X * F.Pm)
  calc
    (g • F.Pp) * (g • X) * (g • F.Pm) =
        (g • (F.Pp * X)) * (g • F.Pm) := by rw [← unitConjugation_mul]
    _ = g • ((F.Pp * X) * F.Pm) := by rw [← unitConjugation_mul]

/-- Inner conjugation transports the `+1` Peirce component to the corresponding component
of the conjugated frame. -/
theorem conjugateFrame_gradeP1 (g : Aˣ) (F : TripotentFrame A) (X : A) :
    (conjugateFrame g F).gradeP1 (g • X) = g • F.gradeP1 X := by
  unfold TripotentFrame.gradeP1
  rw [conjugateFrame_P0]
  change (g • F.Pp) * (g • X) * (g • F.P0) +
      (g • F.P0) * (g • X) * (g • F.Pm) =
    g • (F.Pp * X * F.P0 + F.P0 * X * F.Pm)
  calc
    (g • F.Pp) * (g • X) * (g • F.P0) +
        (g • F.P0) * (g • X) * (g • F.Pm) =
      (g • (F.Pp * X)) * (g • F.P0) + (g • (F.P0 * X)) * (g • F.Pm) := by
        congr 1
        · rw [← unitConjugation_mul]
        · rw [← unitConjugation_mul]
    _ = g • ((F.Pp * X) * F.P0) + g • ((F.P0 * X) * F.Pm) := by
      congr 1
      · rw [← unitConjugation_mul]
      · rw [← unitConjugation_mul]
    _ = g • ((F.Pp * X) * F.P0 + (F.P0 * X) * F.Pm) := by
      rw [unitConjugation_add]

/-- Inner conjugation transports the grade-zero Peirce component to the corresponding component
of the conjugated frame. -/
theorem conjugateFrame_grade0 (g : Aˣ) (F : TripotentFrame A) (X : A) :
    (conjugateFrame g F).grade0 (g • X) = g • F.grade0 X := by
  unfold TripotentFrame.grade0
  rw [conjugateFrame_P0]
  change (g • F.Pp) * (g • X) * (g • F.Pp) +
      (g • F.P0) * (g • X) * (g • F.P0) +
      (g • F.Pm) * (g • X) * (g • F.Pm) =
    g • (F.Pp * X * F.Pp + F.P0 * X * F.P0 + F.Pm * X * F.Pm)
  calc
    (g • F.Pp) * (g • X) * (g • F.Pp) +
        (g • F.P0) * (g • X) * (g • F.P0) +
        (g • F.Pm) * (g • X) * (g • F.Pm) =
      g • (F.Pp * X * F.Pp) + g • (F.P0 * X * F.P0) +
        g • (F.Pm * X * F.Pm) := by
        rw [← unitConjugation_mul_three, ← unitConjugation_mul_three,
          ← unitConjugation_mul_three]
    _ = g • ((F.Pp * X * F.Pp + F.P0 * X * F.P0) + F.Pm * X * F.Pm) := by
      rw [unitConjugation_add, unitConjugation_add]

/-- Inner conjugation transports the `-1` Peirce component to the corresponding component
of the conjugated frame. -/
theorem conjugateFrame_gradeM1 (g : Aˣ) (F : TripotentFrame A) (X : A) :
    (conjugateFrame g F).gradeM1 (g • X) = g • F.gradeM1 X := by
  unfold TripotentFrame.gradeM1
  rw [conjugateFrame_P0]
  change (g • F.P0) * (g • X) * (g • F.Pp) +
      (g • F.Pm) * (g • X) * (g • F.P0) =
    g • (F.P0 * X * F.Pp + F.Pm * X * F.P0)
  calc
    (g • F.P0) * (g • X) * (g • F.Pp) +
        (g • F.Pm) * (g • X) * (g • F.P0) =
      (g • (F.P0 * X)) * (g • F.Pp) + (g • (F.Pm * X)) * (g • F.P0) := by
        congr 1
        · rw [← unitConjugation_mul]
        · rw [← unitConjugation_mul]
    _ = g • ((F.P0 * X) * F.Pp) + g • ((F.Pm * X) * F.P0) := by
      congr 1
      · rw [← unitConjugation_mul]
      · rw [← unitConjugation_mul]
    _ = g • ((F.P0 * X) * F.Pp + (F.Pm * X) * F.P0) := by
      rw [unitConjugation_add]

/-- Inner conjugation transports the `-2` Peirce component to the corresponding component
of the conjugated frame. -/
theorem conjugateFrame_gradeM2 (g : Aˣ) (F : TripotentFrame A) (X : A) :
    (conjugateFrame g F).gradeM2 (g • X) = g • F.gradeM2 X := by
  change (g • F.Pm) * (g • X) * (g • F.Pp) = g • (F.Pm * X * F.Pp)
  calc
    (g • F.Pm) * (g • X) * (g • F.Pp) =
        (g • (F.Pm * X)) * (g • F.Pp) := by rw [← unitConjugation_mul]
    _ = g • ((F.Pm * X) * F.Pp) := by rw [← unitConjugation_mul]

/-- The isotropy subgroup of `F` consists exactly of units commuting with both projectors. -/
theorem stabilizer_iff_commutes_with_projectors (F : TripotentFrame A) (g : Aˣ) :
    g ∈ MulAction.stabilizer Aˣ F ↔
      (g : A) * F.Pp = F.Pp * (g : A) ∧
      (g : A) * F.Pm = F.Pm * (g : A) := by
  change conjugateFrame g F = F ↔ _
  constructor
  · intro h
    have hPp := congrArg TripotentFrame.Pp h
    have hPm := congrArg TripotentFrame.Pm h
    change (g : A) * F.Pp * (↑(g⁻¹) : A) = F.Pp at hPp
    change (g : A) * F.Pm * (↑(g⁻¹) : A) = F.Pm at hPm
    have hPp_stab : g ∈ MulAction.stabilizer Aˣ F.Pp := by
      change (g : A) * F.Pp * (↑(g⁻¹) : A) = F.Pp
      exact hPp
    have hPm_stab : g ∈ MulAction.stabilizer Aˣ F.Pm := by
      change (g : A) * F.Pm * (↑(g⁻¹) : A) = F.Pm
      exact hPm
    exact ⟨
      (InfoGeometry.Canonical.IdempotentOrbitContracts.stabilizer_iff_commute F.Pp g).mp hPp_stab,
      (InfoGeometry.Canonical.IdempotentOrbitContracts.stabilizer_iff_commute F.Pm g).mp hPm_stab⟩
  · rintro ⟨hPp, hPm⟩
    apply frame_ext
    · calc
        (g : A) * F.Pp * (↑(g⁻¹) : A) = F.Pp * (g : A) * (↑(g⁻¹) : A) := by rw [hPp]
        _ = F.Pp := by simp [mul_assoc]
    · calc
        (g : A) * F.Pm * (↑(g⁻¹) : A) = F.Pm * (g : A) * (↑(g⁻¹) : A) := by rw [hPm]
        _ = F.Pm := by simp [mul_assoc]

/-- The inner-conjugacy orbit of `F` is the homogeneous quotient by its actual isotropy subgroup.

The orbit on the left is a subtype of `TripotentFrame A`; no claim is made that it is all frames. -/
noncomputable def orbitEquivHomogeneousQuotient (F : TripotentFrame A) :
    MulAction.orbit Aˣ F ≃ Aˣ ⧸ MulAction.stabilizer Aˣ F :=
  MulAction.orbitEquivQuotientStabilizer Aˣ F

/-- Equivalently, the quotient `Aˣ / H` parametrizes precisely the conjugates of `F`. -/
noncomputable def homogeneousQuotientEquivOrbit (F : TripotentFrame A) :
    (Aˣ ⧸ MulAction.stabilizer Aˣ F) ≃ MulAction.orbit Aˣ F :=
  (orbitEquivHomogeneousQuotient F).symm

/-- The conjugacy orbit is transitive under the restricted unit action. -/
theorem orbit_isHomogeneousSpace (F : TripotentFrame A) :
    InfoGeometry.Core.IsHomogeneousSpace Aˣ (MulAction.orbit Aˣ F) := by
  intro x y
  obtain ⟨g₁, hg₁⟩ := MulAction.mem_orbit_iff.mp x.property
  obtain ⟨g₂, hg₂⟩ := MulAction.mem_orbit_iff.mp y.property
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  apply Subtype.ext
  calc
    (g₂ * g₁⁻¹) • x.val = (g₂ * g₁⁻¹) • (g₁ • F) := by rw [← hg₁]
    _ = g₂ • F := by simp [mul_smul]
    _ = y.val := hg₂

end InfoGeometry.SuperGrassmannian.TripotentFrameHomogeneousOrbit
