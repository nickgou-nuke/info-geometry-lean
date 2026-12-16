/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.Restored436.Digit436.SpinDet
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Incidence, rank-one matrices and the mixed logarithmic pairing

Coordinates represent a vector and a covector. The mixed pairing is given
by its algebraic formula on the open set where evaluation is nonzero.
The statements concern vector spaces, with no global manifold assumptions.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.Incidence

variable {F ι : Type*} [Field F] [Fintype ι]

/-- On incidence, the unnormalised operator has square zero. -/
theorem incident_square_zero (z w : ι → F) (h : dotProduct z w = 0) :
    Matrix.vecMulVec z w * Matrix.vecMulVec z w = 0 := by
  rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm w z, h, zero_smul]
  ext
  simp

/-- A reciprocal is used only on the non-incident domain. -/
def projector (z w : ι → F) (_ : dotProduct z w ≠ 0) : Matrix ι ι F :=
  (dotProduct z w)⁻¹ • Matrix.vecMulVec z w

theorem projector_idem (z w : ι → F) (h : dotProduct z w ≠ 0) :
    projector z w h * projector z w h = projector z w h := by
  unfold projector
  rw [smul_mul_assoc, mul_smul_comm, Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm w z]
  ext i j
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- Rescaling the representatives preserves the normalised operator. -/
theorem projector_rescale (z w : ι → F) (a b : F)
    (h : dotProduct z w ≠ 0) (h' : dotProduct (a • z) (b • w) ≠ 0) :
    projector (a • z) (b • w) h' = projector z w h := by
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul] at h'
  have hb : b ≠ 0 := left_ne_zero_of_mul h'
  have ha : a ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul h')
  ext i j
  simp only [projector, smul_dotProduct, dotProduct_smul, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- Algebraic mixed derivative formula for log of the evaluation pairing. -/
def mixed (z w : ι → F) (_ : dotProduct z w ≠ 0) (u v : ι → F) : F :=
  (dotProduct u v * dotProduct z w - dotProduct u w * dotProduct z v) /
    dotProduct z w ^ 2

/-- The left radical consists exactly of changes along the representative. -/
theorem mixed_left (z w : ι → F) (h : dotProduct z w ≠ 0) (u : ι → F) :
    (∀ v, mixed z w h u v = 0) ↔ ∃ a : F, u = a • z := by
  classical
  constructor
  · intro hz
    refine ⟨dotProduct u w / dotProduct z w, ?_⟩
    funext i
    have hi := hz (Pi.single i 1)
    rw [mixed, dotProduct_single_one, dotProduct_single_one, div_eq_zero_iff] at hi
    have he := sub_eq_zero.mp (hi.resolve_right (pow_ne_zero _ h))
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
    exact (eq_div_iff h).mpr he
  · rintro ⟨a, rfl⟩ v
    rw [mixed, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring

theorem mixed_right (z w : ι → F) (h : dotProduct z w ≠ 0) (v : ι → F) :
    (∀ u, mixed z w h u v = 0) ↔ ∃ b : F, v = b • w := by
  have h' : dotProduct w z ≠ 0 := (dotProduct_comm w z).trans_ne h
  rw [← mixed_left w z h']
  apply forall_congr'
  intro u
  rw [mixed, mixed, dotProduct_comm v u, dotProduct_comm w z, dotProduct_comm v z,
    dotProduct_comm w u, mul_comm (dotProduct z v)]

/-- The incidence test can give a projector while the two-spinor
determinant vanishes, even for linearly independent representatives. -/
theorem projector_zero_momentum (F : Type*) [Field F] :
    ∃ z y : Fin 4 → F, ∃ h : dotProduct z (SpinDet.dual y) ≠ 0,
      LinearIndependent F ![z, y] ∧
      projector z (SpinDet.dual y) h * projector z (SpinDet.dual y) h =
        projector z (SpinDet.dual y) h ∧
      (SpinDet.momentum (SpinDet.spin z) (SpinDet.spin y)).det = 0 := by
  obtain ⟨z, y, hi, h, _, hd⟩ := SpinDet.nonincident_zero_det F
  exact ⟨z, y, h, hi, projector_idem _ _ _, hd⟩

end InfoGeometry.Arithmetic.Incidence
