/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Lie.CompactZornLie
import InfoGeometry.Algebra.ZornPinorReconstruction
import Mathlib.Algebra.Star.UnitaryStarAlgAut

/-!
# Native real quaternions and the quaternion slice of Zorn

The source coordinates `(a,x)` have product with negative cross product.  They
are identified with Mathlib's Hamilton quaternions by `(a,x) ↦ (a,-x)`.
The vector sign reversal reverses the orientation of the four real source
coordinates, so global period signs must not be transported without that
orientation change.

The map into Zorn reuses `ZornPinorReconstruction.quaternionEmbedding`.
Its multiplication and injectivity proofs remain owned by that existing module.

This module uses the native quaternion ring and native unitary group.  The
target Zorn carrier retains its existing nonassociative product; only the
displayed image is quaternionic.  No smooth integration, covering map onto
`SO(3)`, manifold volume or integral charge is asserted here.
-/

noncomputable section

namespace InfoGeometry.Lie.CompactZorn

open InfoGeometry.Algebra

/-- Source scalar/vector coordinates with the Hamilton-quaternion sign fixed. -/
def quaternionCoordinates : (ℝ × Compact) ≃ₗ[ℝ] Quaternion ℝ where
  toFun p := ⟨p.1, -p.2 0, -p.2 1, -p.2 2⟩
  invFun q := (q.re, ![-q.imI, -q.imJ, -q.imK])
  left_inv p := by
    apply Prod.ext
    · rfl
    · funext i
      fin_cases i <;> simp
  right_inv q := by
    apply Quaternion.ext <;> simp
  map_add' p q := by
    apply Quaternion.ext <;> simp <;> ring
  map_smul' r p := by
    apply Quaternion.ext <;> simp [mul_neg]

@[simp] theorem quaternionCoordinates_re (a : ℝ) (x : Compact) :
    (quaternionCoordinates (a, x)).re = a := rfl

@[simp] theorem quaternionCoordinates_imI (a : ℝ) (x : Compact) :
    (quaternionCoordinates (a, x)).imI = -x 0 := rfl

@[simp] theorem quaternionCoordinates_imJ (a : ℝ) (x : Compact) :
    (quaternionCoordinates (a, x)).imJ = -x 1 := rfl

@[simp] theorem quaternionCoordinates_imK (a : ℝ) (x : Compact) :
    (quaternionCoordinates (a, x)).imK = -x 2 := rfl

@[simp] theorem quaternionCoordinates_zero_scalar (x : Compact) :
    quaternionCoordinates (0, x) = quaternion x := rfl

/-- The four-dimensional quaternion slice of the existing Zorn carrier. -/
def paravectorZorn (a : ℝ) (x : Compact) : ZornVectorMatrix ℝ :=
  ⟨a, x, -x, a⟩

/-- The existing native quaternion embedding into the nonassociative Zorn carrier. -/
def ofQuaternion (q : Quaternion ℝ) : ZornVectorMatrix ℝ :=
  ZornPinorReconstruction.quaternionEmbedding q

theorem ofQuaternion_eq_quaternionEmbedding (q : Quaternion ℝ) :
    ofQuaternion q = ZornPinorReconstruction.quaternionEmbedding q := rfl

@[simp] theorem ofQuaternion_coordinates (a : ℝ) (x : Compact) :
    ofQuaternion (quaternionCoordinates (a, x)) = paravectorZorn a x := by
  apply ZornVectorMatrix.ext
  · rfl
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, paravectorZorn]
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, paravectorZorn]
  · rfl

theorem ofQuaternion_injective : Function.Injective ofQuaternion :=
  ZornPinorReconstruction.quaternionEmbedding_injective

@[simp] theorem ofQuaternion_one :
    ofQuaternion 1 = ZornVectorMatrix.one := by
  apply ZornVectorMatrix.ext
  · simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.one]
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.one]
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.one]
  · simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.one]

@[simp] theorem ofQuaternion_mul (p q : Quaternion ℝ) :
    ofQuaternion (p * q) = ZornVectorMatrix.mul (ofQuaternion p) (ofQuaternion q) :=
  ZornPinorReconstruction.quaternionEmbedding_mul p q

@[simp] theorem ofQuaternion_star (q : Quaternion ℝ) :
    ofQuaternion (star q) = ZornVectorMatrix.conj (ofQuaternion q) := by
  apply ZornVectorMatrix.ext
  · simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.conj]
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.conj]
  · funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.conj]
  · simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.conj]

theorem ofQuaternion_add (p q : Quaternion ℝ) :
    ofQuaternion (p + q) = ZornVectorMatrix.add (ofQuaternion p) (ofQuaternion q) :=
  ZornPinorReconstruction.quaternionEmbedding.map_add p q

theorem ofQuaternion_smul (r : ℝ) (q : Quaternion ℝ) :
    ofQuaternion (r • q) = ZornVectorMatrix.smul r (ofQuaternion q) :=
  ZornPinorReconstruction.quaternionEmbedding.map_smul r q

theorem range_ofQuaternion :
    Set.range ofQuaternion =
      {X : ZornVectorMatrix ℝ | X.a = X.b ∧ X.w = -X.v} := by
  ext X
  constructor
  · rintro ⟨q, rfl⟩
    refine ⟨rfl, ?_⟩
    funext i
    fin_cases i <;> simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding]
  · rintro ⟨hab, hwv⟩
    refine ⟨quaternionCoordinates (X.a, coordinates.symm X.v), ?_⟩
    rw [ofQuaternion_coordinates]
    apply ZornVectorMatrix.ext
    · rfl
    · rfl
    · exact hwv.symm
    · exact hab

/-- Explicit product on source scalar/vector coordinates, inherited from the
native quaternion multiplication rather than installed as a second ring. -/
theorem quaternionCoordinates_mul (a b : ℝ) (x y : Compact) :
    quaternionCoordinates (a, x) * quaternionCoordinates (b, y) =
      quaternionCoordinates
        (a * b - ZornVec3.dot x y, a • y + b • x - coordinates.symm (ZornVec3.cross x y)) := by
  have h0 : coordinates.symm (ZornVec3.cross x y) 0 = x 1 * y 2 - x 2 * y 1 :=
    ZornVec3.cross_coord_zero x y
  have h1 : coordinates.symm (ZornVec3.cross x y) 1 = x 2 * y 0 - x 0 * y 2 :=
    ZornVec3.cross_coord_one x y
  have h2 : coordinates.symm (ZornVec3.cross x y) 2 = x 0 * y 1 - x 1 * y 0 :=
    ZornVec3.cross_coord_two x y
  apply Quaternion.ext <;>
    simp [-coordinates_symm_apply, h0, h1, h2, ZornVec3.dot, Fin.sum_univ_three] <;> ring

theorem paravectorZorn_mul (a b : ℝ) (x y : Compact) :
    ZornVectorMatrix.mul (paravectorZorn a x) (paravectorZorn b y) =
      paravectorZorn (a * b - ZornVec3.dot x y)
        (a • y + b • x - coordinates.symm (ZornVec3.cross x y)) := by
  rw [← ofQuaternion_coordinates, ← ofQuaternion_coordinates, ← ofQuaternion_mul,
    quaternionCoordinates_mul, ofQuaternion_coordinates]

/-- Exact positive quaternion norm on the image of the split Zorn norm. -/
@[simp] theorem norm_ofQuaternion (q : Quaternion ℝ) :
    ZornVectorMatrix.norm (ofQuaternion q) = Quaternion.normSq q := by
  simp [ofQuaternion, ZornPinorReconstruction.quaternionEmbedding, ZornVectorMatrix.norm, ZornVec3.dot,
    Fin.sum_univ_three, Quaternion.normSq_def']
  ring

theorem norm_paravectorZorn (a : ℝ) (x : Compact) :
    ZornVectorMatrix.norm (paravectorZorn a x) = a ^ 2 + ZornVec3.dot x x := by
  simp [paravectorZorn, ZornVectorMatrix.norm, ZornVec3.dot, Fin.sum_univ_three]
  ring

/-- The norm-one carrier is Mathlib's native unitary group, with inverse given
by quaternion conjugation. -/
abbrev UnitQuaternion := unitary (Quaternion ℝ)

theorem mem_unitary_iff_normSq (q : Quaternion ℝ) :
    q ∈ unitary (Quaternion ℝ) ↔ Quaternion.normSq q = 1 := by
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star]
  simp only [← Quaternion.coe_one, Quaternion.coe_inj, and_self]

@[simp] theorem unitQuaternion_normSq (q : UnitQuaternion) :
    Quaternion.normSq (q : Quaternion ℝ) = 1 :=
  (mem_unitary_iff_normSq q).mp q.property

@[simp] theorem unitQuaternion_zorn_norm (q : UnitQuaternion) :
    ZornVectorMatrix.norm (ofQuaternion q) = 1 := by
  rw [norm_ofQuaternion, unitQuaternion_normSq]

theorem paravector_unitary_iff (a : ℝ) (x : Compact) :
    quaternionCoordinates (a, x) ∈ unitary (Quaternion ℝ) ↔
      a ^ 2 + ZornVec3.dot x x = 1 := by
  rw [mem_unitary_iff_normSq, ← norm_ofQuaternion,
    ofQuaternion_coordinates, norm_paravectorZorn]

/-- The scalar part of quaternion conjugation before unit normalization. -/
theorem conjugation_re (u q : Quaternion ℝ) :
    (u * q * star u).re = Quaternion.normSq u * q.re := by
  simp [Quaternion.normSq_def']
  ring

/-- The existing native star-algebra automorphism acts on all four quaternion
coordinates and fixes the real part. -/
theorem unitary_conjugation_re (u : UnitQuaternion) (q : Quaternion ℝ) :
    (Unitary.conjStarAlgAut ℝ (Quaternion ℝ) u q).re = q.re := by
  rw [Unitary.conjStarAlgAut_apply, conjugation_re, unitQuaternion_normSq, one_mul]

theorem unitary_conjugation_normSq (u : UnitQuaternion) (q : Quaternion ℝ) :
    Quaternion.normSq (Unitary.conjStarAlgAut ℝ (Quaternion ℝ) u q) =
      Quaternion.normSq q := by
  simp [Unitary.conjStarAlgAut_apply, map_mul]

theorem unitary_conjugation_pure (u : UnitQuaternion) (x : Compact) :
    (Unitary.conjStarAlgAut ℝ (Quaternion ℝ) u (quaternion x)).re = 0 := by
  rw [unitary_conjugation_re, quaternion_re]

theorem unitary_conjugation_compact_normSq (u : UnitQuaternion) (x : Compact) :
    Quaternion.normSq (Unitary.conjStarAlgAut ℝ (Quaternion ℝ) u (quaternion x)) =
      ZornVec3.dot x x := by
  rw [unitary_conjugation_normSq, quaternion_normSq]

end InfoGeometry.Lie.CompactZorn
