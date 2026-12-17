/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.LinearAlgebra.Ray

/-!
# Forgetting the orientation of a real ray

Positive scalings preserve the ray, while all nonzero real scalings
preserve the projective point. The fibers of the quotient consist of two
distinct antipodal rays. This is a set-theoretic statement that also applies
when the representatives are nonzero exterior blades of fixed degree.
-/

namespace InfoGeometry.Projective.OrientedProjectiveRay

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Descent from positive real multiples to arbitrary nonzero real multiples. -/
noncomputable def forgetOrientation : Module.Ray ℝ V → Projectivization ℝ V :=
  Quotient.lift (fun v : RayVector ℝ V => Projectivization.mk ℝ (v : V) v.2) (by
    intro v w h
    have h' : SameRay ℝ (v : V) (w : V) := h
    obtain ⟨a, _, hav⟩ := h'.exists_pos_right v.2 w.2
    exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨a, hav.symm⟩)

@[simp] theorem forgetOrientation_ray (v : V) (hv : v ≠ 0) :
    forgetOrientation (rayOfNeZero ℝ v hv) = Projectivization.mk ℝ v hv := rfl

@[simp] theorem forgetOrientation_neg (r : Module.Ray ℝ V) :
    forgetOrientation (-r) = forgetOrientation r := by
  induction r using Module.Ray.ind with
  | h v hv =>
    rw [neg_rayOfNeZero, forgetOrientation_ray, forgetOrientation_ray,
      Projectivization.mk_eq_mk_iff']
    exact ⟨-1, neg_one_smul ℝ v⟩

/-- Real scaling has two signs. The sign is the complete ambiguity in the ray. -/
theorem forgetOrientation_eq_iff (r s : Module.Ray ℝ V) :
    forgetOrientation r = forgetOrientation s ↔ r = s ∨ r = -s := by
  constructor
  · induction r using Module.Ray.ind with
    | h v hv =>
      induction s using Module.Ray.ind with
      | h w hw =>
        rw [forgetOrientation_ray, forgetOrientation_ray,
          Projectivization.mk_eq_mk_iff']
        rintro ⟨a, ha⟩
        have ha0 : a ≠ 0 := by
          intro hzero
          apply hv
          rw [← ha, hzero, zero_smul]
        rcases lt_or_gt_of_ne ha0 with haneg | hapos
        · right
          rw [neg_rayOfNeZero, ray_eq_iff, ← ha]
          exact (sameRay_neg_smul_left_iff_of_ne hw ha0).mpr haneg
        · left
          rw [ray_eq_iff, ← ha]
          exact SameRay.sameRay_pos_smul_left w hapos
  · rintro (rfl | rfl)
    · rfl
    · exact forgetOrientation_neg s

/-- Each projective point admits an oriented representative. -/
theorem forgetOrientation_surjective :
    Function.Surjective (forgetOrientation (V := V)) := by
  intro p
  exact ⟨rayOfNeZero ℝ p.rep p.rep_nonzero, Projectivization.mk_rep p⟩

/-- Describe the complete fiber over a ray's image. -/
theorem forgetOrientation_fiber (r : Module.Ray ℝ V) :
    {s | forgetOrientation s = forgetOrientation r} = {r, -r} := by
  ext s
  exact forgetOrientation_eq_iff s r

theorem forgetOrientation_two_rays (p : Projectivization ℝ V) :
    ∃ r : Module.Ray ℝ V,
      r ≠ -r ∧ {s | forgetOrientation s = p} = {r, -r} := by
  obtain ⟨r, rfl⟩ := forgetOrientation_surjective p
  exact ⟨r, Module.Ray.ne_neg_self r, forgetOrientation_fiber r⟩

theorem forgetOrientation_not_injective (v : V) (hv : v ≠ 0) :
    ¬ Function.Injective (forgetOrientation (V := V)) := by
  intro hinj
  let r := rayOfNeZero ℝ v hv
  exact Module.Ray.ne_neg_self r (hinj (forgetOrientation_neg r).symm)

end InfoGeometry.Projective.OrientedProjectiveRay
