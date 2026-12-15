/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.MetricPencilSpectral
import InfoGeometry.Twistor.ProjectiveTwistorIncidence
import Mathlib.Tactic.Ring

/-!
# Certified real frame transport of projective incidence

A frame is a unit of the full real `2 × 2` matrix algebra. Its inverse is
certified by `Units`, and the block action on `(ω, π)` is
`(Cω, (C⁻¹)ᵀπ)`. The incidence identity is

`T_C (Xπ, π) = ((C X Cᵀ) ((C⁻¹)ᵀπ), (C⁻¹)ᵀπ)`.

The matrix multiplication order is retained throughout. The resulting
linear equivalence descends to Mathlib's native real projective quotient
and transports the entire projective incidence line.
-/

noncomputable section

open scoped Matrix LinearAlgebra.Projectivization

namespace InfoGeometry.Twistor.IncidenceFrameAction

open ProjectiveTwistorIncidence
open InfoGeometry.Geometry.MetricPencilSpectral

/-- Invertible matrices with their two-sided inverse certificates. -/
abbrev Frame := Pointˣ

/-- Transposition preserves invertibility and reverses the order of products. -/
abbrev transposeFrame (C : Frame) : Frame :=
  InfoGeometry.Geometry.MetricPencilSpectral.transposeUnit C

/-- A matrix unit acts by a native linear equivalence. -/
def matrixUnitLinearEquiv (C : Frame) : Spinor ≃ₗ[ℝ] Spinor :=
  Matrix.toLin'OfInv
    (M := ((C⁻¹ : Frame) : Point)) (M' := (C : Point))
    (by simp) (by simp)

@[simp] theorem matrixUnitLinearEquiv_apply (C : Frame) (π : Spinor) :
    matrixUnitLinearEquiv C π = (C : Point) *ᵥ π := rfl

@[simp] theorem matrixUnitLinearEquiv_symm_apply (C : Frame) (π : Spinor) :
    (matrixUnitLinearEquiv C).symm π = ((C⁻¹ : Frame) : Point) *ᵥ π := rfl

/-- The primary spinor carries the inverse-transpose action. -/
def dualSpinorLinearEquiv (C : Frame) : Spinor ≃ₗ[ℝ] Spinor :=
  matrixUnitLinearEquiv (transposeFrame C⁻¹)

@[simp] theorem dualSpinorLinearEquiv_apply (C : Frame) (π : Spinor) :
    dualSpinorLinearEquiv C π = ((C⁻¹ : Frame) : Point)ᵀ *ᵥ π := rfl

/-- The real block action on the full four-dimensional incidence carrier. -/
def frameLinearEquiv (C : Frame) : TwistorSpace ≃ₗ[ℝ] TwistorSpace :=
  (matrixUnitLinearEquiv C).prodCongr (dualSpinorLinearEquiv C)

@[simp] theorem frameLinearEquiv_apply (C : Frame) (Z : TwistorSpace) :
    frameLinearEquiv C Z =
      ((C : Point) *ᵥ Z.1, ((C⁻¹ : Frame) : Point)ᵀ *ᵥ Z.2) := rfl

/-- Congruence of the point matrix under a change of real frame. -/
abbrev framePoint (C : Frame) (X : Point) : Point :=
  congruenceMatrix C X

@[simp] theorem transpose_mul_inverseTranspose (C : Frame) :
    (C : Point)ᵀ * ((C⁻¹ : Frame) : Point)ᵀ = 1 := by
  rw [← Matrix.transpose_mul]
  simp

@[simp] theorem inverseTranspose_mul_transpose (C : Frame) :
    ((C⁻¹ : Frame) : Point)ᵀ * (C : Point)ᵀ = 1 := by
  rw [← Matrix.transpose_mul]
  simp

/-- The incidence identity with the certified inverse-transpose spinor action. -/
theorem frameLinearEquiv_incidence (C : Frame) (X : Point) (π : Spinor) :
    frameLinearEquiv C (incidenceLinearMap X π) =
      incidenceLinearMap (framePoint C X) (dualSpinorLinearEquiv C π) := by
  apply Prod.ext
  · change (C : Point) *ᵥ (X *ᵥ π) =
      ((C : Point) * X * (C : Point)ᵀ) *ᵥ
        (((C⁻¹ : Frame) : Point)ᵀ *ᵥ π)
    simp only [Matrix.mulVec_mulVec, mul_assoc,
      transpose_mul_inverseTranspose, mul_one]
  · rfl

@[simp] theorem framePoint_one (X : Point) : framePoint 1 X = X := by
  simp [framePoint, congruenceMatrix]

theorem framePoint_mul (C D : Frame) (X : Point) :
    framePoint (C * D) X = framePoint C (framePoint D X) := by
  simp only [framePoint, congruenceMatrix, Units.val_mul, Matrix.transpose_mul, mul_assoc]

theorem framePoint_sub (C : Frame) (X Y : Point) :
    framePoint C (X - Y) = framePoint C X - framePoint C Y := by
  simp only [framePoint, congruenceMatrix, mul_sub, sub_mul]

theorem framePoint_det (C : Frame) (X : Point) :
    (framePoint C X).det = (C : Point).det ^ 2 * X.det := by
  simp only [framePoint, congruenceMatrix, Matrix.det_mul, Matrix.det_transpose]
  ring

theorem frame_det_ne_zero (C : Frame) : (C : Point).det ≠ 0 := by
  have h : (C : Point).det * (((C⁻¹ : Frame) : Point).det) = 1 := by
    rw [← Matrix.det_mul]
    simp
  intro hz
  rw [hz, zero_mul] at h
  exact zero_ne_one h

/-- Singular separation is invariant under every certified real frame. -/
theorem framePoint_separation_det_zero_iff (C : Frame) (X Y : Point) :
    (framePoint C X - framePoint C Y).det = 0 ↔ (X - Y).det = 0 := by
  rw [← framePoint_sub, framePoint_det, mul_eq_zero]
  simp [pow_ne_zero 2 (frame_det_ne_zero C)]

@[simp] theorem frameLinearEquiv_one_apply (Z : TwistorSpace) :
    frameLinearEquiv 1 Z = Z := by
  simp only [frameLinearEquiv_apply, inv_one, Units.val_one,
    Matrix.transpose_one, Matrix.one_mulVec, Prod.mk.eta]

theorem frameLinearEquiv_mul_apply (C D : Frame) (Z : TwistorSpace) :
    frameLinearEquiv (C * D) Z = frameLinearEquiv C (frameLinearEquiv D Z) := by
  simp only [frameLinearEquiv_apply, Units.val_mul, mul_inv_rev,
    Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-- A native linear equivalence induces an equivalence of projective quotients. -/
def projectivizeLinearEquiv {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) : ℙ ℝ V ≃ ℙ ℝ W where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    refine Projectivization.ind (p := p) ?_
    intro v hv
    simp only [Projectivization.map_mk, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
  right_inv p := by
    refine Projectivization.ind (p := p) ?_
    intro w hw
    simp only [Projectivization.map_mk, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]

@[simp] theorem projectivizeLinearEquiv_mk {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (v : V) (hv : v ≠ 0) :
    projectivizeLinearEquiv e (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (e v) (by
        intro hz
        exact hv (e.injective (by simpa using hz))) := rfl

/-- The frame action on the actual projective twistor quotient. -/
def projectiveFrame (C : Frame) : ProjectiveTwistor ≃ ProjectiveTwistor :=
  projectivizeLinearEquiv (frameLinearEquiv C)

/-- The inverse-transpose action on projective primary spinors. -/
def projectiveSpinorFrame (C : Frame) : ProjectiveSpinor ≃ ProjectiveSpinor :=
  projectivizeLinearEquiv (dualSpinorLinearEquiv C)

/-- The representative incidence identity descends to the native quotient. -/
theorem projectiveFrame_incidenceMap (C : Frame) (X : Point) (p : ProjectiveSpinor) :
    projectiveFrame C (projectiveIncidenceMap X p) =
      projectiveIncidenceMap (framePoint C X) (projectiveSpinorFrame C p) := by
  refine Projectivization.ind (p := p) ?_
  intro π hπ
  simp only [projectiveFrame, projectiveSpinorFrame, projectiveIncidenceMap_mk,
    projectivizeLinearEquiv_mk]
  apply (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).2
  exact ⟨1, by simpa only [one_smul] using (frameLinearEquiv_incidence C X π).symm⟩

/-- All points of an incidence line are transported to the congruent line. -/
theorem projectiveFrame_image_line (C : Frame) (X : Point) :
    projectiveFrame C '' projectiveLine X = projectiveLine (framePoint C X) := by
  rw [projectiveLine_eq_range, projectiveLine_eq_range]
  ext p
  constructor
  · rintro ⟨q, ⟨r, rfl⟩, rfl⟩
    exact ⟨projectiveSpinorFrame C r, (projectiveFrame_incidenceMap C X r).symm⟩
  · rintro ⟨r, rfl⟩
    refine ⟨projectiveIncidenceMap X ((projectiveSpinorFrame C).symm r),
      Set.mem_range_self _, ?_⟩
    rw [projectiveFrame_incidenceMap, Equiv.apply_symm_apply]

theorem projectiveFrame_mem_line_iff (C : Frame) (X : Point) (p : ProjectiveTwistor) :
    projectiveFrame C p ∈ projectiveLine (framePoint C X) ↔ p ∈ projectiveLine X := by
  constructor
  · intro hp
    rw [← projectiveFrame_image_line] at hp
    rcases hp with ⟨q, hq, hqp⟩
    have h : q = p := (projectiveFrame C).injective hqp
    simpa only [h] using hq
  · intro hp
    rw [← projectiveFrame_image_line]
    exact ⟨p, hp, rfl⟩

@[simp] theorem projectiveFrame_one : projectiveFrame 1 = 1 := by
  apply Equiv.ext
  intro p
  change projectiveFrame 1 p = p
  refine Projectivization.ind (p := p) ?_
  intro Z hZ
  simp only [projectiveFrame, projectivizeLinearEquiv_mk, frameLinearEquiv_one_apply]

theorem projectiveFrame_mul (C D : Frame) :
    projectiveFrame (C * D) = projectiveFrame C * projectiveFrame D := by
  apply Equiv.ext
  intro p
  change projectiveFrame (C * D) p = projectiveFrame C (projectiveFrame D p)
  refine Projectivization.ind (p := p) ?_
  intro Z hZ
  simp only [projectiveFrame, projectivizeLinearEquiv_mk, frameLinearEquiv_mul_apply]

/-- The projective frame transformations form a genuine group action. -/
def projectiveFrameAction : Frame →* Equiv.Perm ProjectiveTwistor where
  toFun := projectiveFrame
  map_one' := projectiveFrame_one
  map_mul' := projectiveFrame_mul

end InfoGeometry.Twistor.IncidenceFrameAction
