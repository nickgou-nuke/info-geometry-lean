/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Group

/-!
# Ordered transport around a subdivided twisted loop

The product of the first n arrows is written with the latest arrow on the
left. Internal frames cancel. The final frame is constrained by a twist of
the initial frame. These are group identities on an overlap where all
arrows are invertible, without any assumption on integral extensions.
-/

namespace InfoGeometry.Arithmetic.TwistedReturn

variable {G : Type*} [Group G]

/-- Composite transport up to vertex n. -/
noncomputable def path (A : ℕ → G) : ℕ → G :=
  Nat.rec (motive := fun _ => G) 1 fun i P => A i * P

/-- The frame at the cut prescribed by the two paths and initial comparison. -/
noncomputable def frame (A B : ℕ → G) (x : G) (i : ℕ) : G := path B i * x * (path A i)⁻¹

theorem frame_step (A B : ℕ → G) (x : G) (i : ℕ) :
    B i * frame A B x i = frame A B x (i + 1) * A i := by
  change B i * (path B i * x * (path A i)⁻¹) =
    (B i * path B i * x * (A i * path A i)⁻¹) * A i
  group

/-- The overlap equation determines every internal comparison, including
the last one. Outside this finite interval no frame is prescribed. -/
theorem frame_forced {A B h : ℕ → G} {x : G} {n : ℕ} (h0 : h 0 = x)
    (hs : ∀ i < n, B i * h i = h (i + 1) * A i) :
    ∀ i ≤ n, h i = frame A B x i := by
  intro i
  induction i with
  | zero => intro _; simp [frame, path, h0]
  | succ i ih =>
    intro hi
    apply mul_right_cancel (b := A i)
    rw [← hs i hi, ih (Nat.le_of_succ_le hi), frame_step]

/-- Internal comparison data exist precisely when the two ordered returns
are twisted conjugate by the specified initial frame. -/
theorem twisted_return_iff (σ : G →* G) (A B : ℕ → G) (x : G) (n : ℕ) :
    (∃ h : ℕ → G, h 0 = x ∧ h n = σ x ∧ ∀ i < n, B i * h i = h (i + 1) * A i) ↔
    path B n = σ x * path A n * x⁻¹ := by
  constructor
  · rintro ⟨h, h0, hn, hs⟩
    rw [← hn, frame_forced h0 hs n le_rfl, frame]
    group
  · intro he
    refine ⟨frame A B x, by simp [frame, path], ?_, fun i _ => frame_step A B x i⟩
    rw [frame, he]
    group

/-- Re-cutting a twisted loop requires transporting the initial segment
through the twist. -/
theorem change_cut (σ : G →* G) (U V : G) :
    σ U * V = σ U * (V * U) * U⁻¹ := by
  group

end InfoGeometry.Arithmetic.TwistedReturn
