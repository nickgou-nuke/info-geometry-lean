/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentCartan
import InfoGeometry.Core.IdempotentTangent
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Real symmetric Grassmann tangent projection from the existing Peirce operation

For a symmetric idempotent `P`, the native real submodule of symmetric solutions
of `P * H + H * P = H` is the range of `oddPart P` after symmetrization.
The residual is orthogonal to that submodule for the Frobenius trace pairing,
and the resulting decomposition satisfies the exact Pythagoras identity.

Source comparison: `google-deepmind/formal-papers`, revision
`c28811be418dce558b225fd513bc3756df808472`,
`PaperLib/Geometry/Manifold/GrassmannProjector.lean`. The construction here
uses the existing repository Peirce owners and the pinned native Mathlib API;
it introduces no PaperLib dependency or alternative matrix module instance.
The tangent carrier is algebraic; no manifold or Riemannian-Hessian theorem
is asserted by this module.
-/

noncomputable section

namespace InfoGeometry.Geometry.RealGrassmannTangent

open InfoGeometry.Core.IdempotentCartan
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Core.PeirceTangent
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- The native real submodule of symmetric first-order idempotent directions. -/
def tangentSubspace (P : Mat) : Submodule ℝ Mat where
  carrier := {H | H.IsSymm ∧ P * H + H * P = H}
  zero_mem' := ⟨Matrix.isSymm_zero, by simp⟩
  add_mem' := by
    intro H J hH hJ
    refine ⟨hH.1.add hJ.1, ?_⟩
    calc
      P * (H + J) + (H + J) * P =
          (P * H + H * P) + (P * J + J * P) := by noncomm_ring
      _ = H + J := by rw [hH.2, hJ.2]
  smul_mem' := by
    intro c H hH
    refine ⟨hH.1.smul c, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hH.2]

@[simp] theorem mem_tangentSubspace (P H : Mat) :
    H ∈ tangentSubspace P ↔ H.IsSymm ∧ P * H + H * P = H := Iff.rfl

/-- Symmetrization as a native real linear map, using Mathlib's transpose map. -/
def symmetrize : Mat →ₗ[ℝ] Mat :=
  (1 / 2 : ℝ) • (LinearMap.id + (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap)

omit [Fintype n] [DecidableEq n] in
@[simp] theorem symmetrize_apply (X : Mat) :
    symmetrize X = (1 / 2 : ℝ) • (X + Xᵀ) := rfl

omit [Fintype n] [DecidableEq n] in
theorem symmetrize_isSymm (X : Mat) : (symmetrize X).IsSymm :=
  (Matrix.isSymm_add_transpose_self X).smul (1 / 2 : ℝ)

omit [Fintype n] [DecidableEq n] in
theorem symmetrize_of_isSymm {H : Mat} (hH : H.IsSymm) : symmetrize H = H := by
  rw [symmetrize_apply, hH.eq]
  module

/-- The real symmetric Grassmann tangent map is symmetrization followed by
the existing Peirce odd operation. -/
def tangentProjection (P : Mat) : Mat →ₗ[ℝ] Mat where
  toFun X := oddPart P (symmetrize X)
  map_add' X Y := by rw [map_add, oddPart_add]
  map_smul' c X := by
    change oddPart P (symmetrize (c • X)) = c • oddPart P (symmetrize X)
    rw [map_smul]
    simp only [oddPart, component10, component01, Matrix.mul_smul,
      Matrix.smul_mul, smul_add]

@[simp] theorem tangentProjection_apply (P X : Mat) :
    tangentProjection P X = oddPart P (symmetrize X) := rfl

/-- The external double-commutator formula is exactly the existing Peirce map. -/
theorem tangentProjection_eq_double_commutator {P : Mat} (hP : P * P = P) (X : Mat) :
    tangentProjection P X =
      P * (P * symmetrize X - symmetrize X * P) -
        (P * symmetrize X - symmetrize X * P) * P :=
  odd_eq_double_commutator hP (symmetrize X)

private theorem oddPart_isSymm {P H : Mat} (hP : P.IsSymm) (hH : H.IsSymm) :
    (oddPart P H).IsSymm := by
  change (oddPart P H)ᵀ = oddPart P H
  simp only [oddPart, component10, component01, complementIdempotent,
    Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_sub,
    Matrix.transpose_one, hP.eq, hH.eq]
  noncomm_ring

private theorem oddPart_fixed_iff {P : Mat} (hP : P * P = P) (H : Mat) :
    oddPart P H = H ↔ P * H + H * P = H := by
  rw [odd_eq_double_commutator hP]
  exact (tangent_iff_adjoint_square_eq_self hP).symm

/-- The projection lands in the actual native symmetric tangent submodule. -/
theorem tangentProjection_mem {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) (X : Mat) :
    tangentProjection P X ∈ tangentSubspace P := by
  refine ⟨oddPart_isSymm hPs (symmetrize_isSymm X), ?_⟩
  exact (oddPart_fixed_iff hP _).mp ((projection_laws hP (symmetrize X)).2.2.2)

/-- A tangent direction is fixed by the projection. -/
theorem tangentProjection_fixed {P H : Mat} (hP : P * P = P)
    (hH : H ∈ tangentSubspace P) : tangentProjection P H = H := by
  rw [tangentProjection_apply, symmetrize_of_isSymm hH.1]
  exact (oddPart_fixed_iff hP H).mpr hH.2

/-- Mathlib's native projection predicate on the exact symmetric tangent carrier. -/
theorem tangentProjection_isProj {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) :
    LinearMap.IsProj (tangentSubspace P) (tangentProjection P) :=
  ⟨tangentProjection_mem hP hPs, fun _ hH => tangentProjection_fixed hP hH⟩

theorem tangentProjection_fixed_iff {P : Mat} (hP : P * P = P) (hPs : P.IsSymm)
    (H : Mat) : tangentProjection P H = H ↔ H ∈ tangentSubspace P := by
  constructor
  · intro h
    rw [← h]
    exact tangentProjection_mem hP hPs H
  · exact tangentProjection_fixed hP

/-- This is the full range, not merely a chosen family of tangent directions. -/
theorem range_tangentProjection {P : Mat} (hP : P * P = P) (hPs : P.IsSymm) :
    LinearMap.range (tangentProjection P) = tangentSubspace P :=
  (tangentProjection_isProj hP hPs).range

theorem tangentProjection_idempotent {P : Mat} (hP : P * P = P) (hPs : P.IsSymm)
    (X : Mat) : tangentProjection P (tangentProjection P X) = tangentProjection P X :=
  tangentProjection_fixed hP (tangentProjection_mem hP hPs X)

private theorem trace_oddPart_mul (P X Y : Mat) :
    Matrix.trace (oddPart P X * Y) = Matrix.trace (X * oddPart P Y) := by
  have rotate (a x b y : Mat) :
      Matrix.trace (a * x * b * y) = Matrix.trace (x * (b * y * a)) := by
    calc
      Matrix.trace (a * x * b * y) = Matrix.trace (a * (x * b * y)) := by
        simp only [mul_assoc]
      _ = Matrix.trace ((x * b * y) * a) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (x * (b * y * a)) := by simp only [mul_assoc]
  change Matrix.trace ((P * X * (1 - P) + (1 - P) * X * P) * Y) =
    Matrix.trace (X * (P * Y * (1 - P) + (1 - P) * Y * P))
  simp only [add_mul, mul_add, Matrix.trace_add]
  rw [rotate P X (1 - P) Y, rotate (1 - P) X P Y]
  exact add_comm _ _

private theorem trace_symmetrize_mul (X : Mat) {H : Mat} (hH : H.IsSymm) :
    Matrix.trace (symmetrize X * H) = Matrix.trace (Xᵀ * H) := by
  have htr : Matrix.trace (X * H) = Matrix.trace (Xᵀ * H) := by
    simpa only [hH.eq] using (Matrix.trace_transpose_mul X H).symm
  simp only [symmetrize_apply, Matrix.smul_mul, add_mul, Matrix.trace_smul,
    Matrix.trace_add, smul_eq_mul]
  rw [htr]
  ring

/-- Pairing with any symmetric tangent direction is unchanged by projection. -/
theorem tangentProjection_trace_pairing {P H : Mat} (hP : P * P = P)
    (hPs : P.IsSymm) (hH : H ∈ tangentSubspace P) (X : Mat) :
    Matrix.trace ((tangentProjection P X)ᵀ * H) = Matrix.trace (Xᵀ * H) := by
  rw [(tangentProjection_mem hP hPs X).1.eq, tangentProjection_apply,
    trace_oddPart_mul, (oddPart_fixed_iff hP H).mpr hH.2]
  exact trace_symmetrize_mul X hH.1

/-- Together with membership, this is the defining Frobenius orthogonality
property of the projection onto the symmetric tangent subspace. -/
theorem tangentProjection_residual_orthogonal {P H : Mat} (hP : P * P = P)
    (hPs : P.IsSymm) (hH : H ∈ tangentSubspace P) (X : Mat) :
    Matrix.trace ((X - tangentProjection P X)ᵀ * H) = 0 := by
  rw [Matrix.transpose_sub, sub_mul, Matrix.trace_sub,
    tangentProjection_trace_pairing hP hPs hH X, sub_self]

/-- Exact Frobenius Pythagoras on the full real matrix space. -/
theorem tangentProjection_pythagoras {P : Mat} (hP : P * P = P)
    (hPs : P.IsSymm) (X : Mat) :
    Matrix.trace (Xᵀ * X) =
      Matrix.trace ((tangentProjection P X)ᵀ * tangentProjection P X) +
        Matrix.trace ((X - tangentProjection P X)ᵀ * (X - tangentProjection P X)) := by
  let Q := tangentProjection P X
  let R := X - Q
  have hRQ : Matrix.trace (Rᵀ * Q) = 0 :=
    tangentProjection_residual_orthogonal hP hPs (tangentProjection_mem hP hPs X) X
  have hQR : Matrix.trace (Qᵀ * R) = 0 := by
    calc
      Matrix.trace (Qᵀ * R) = Matrix.trace ((Qᵀ * R)ᵀ) :=
        (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Rᵀ * Q) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := hRQ
  have hsum : X = Q + R := by dsimp [R]; abel
  change Matrix.trace (Xᵀ * X) = Matrix.trace (Qᵀ * Q) + Matrix.trace (Rᵀ * R)
  calc
    Matrix.trace (Xᵀ * X) = Matrix.trace ((Q + R)ᵀ * (Q + R)) := by rw [← hsum]
    _ = Matrix.trace (Qᵀ * Q) + Matrix.trace (Rᵀ * R) := by
      simp only [Matrix.transpose_add, add_mul, mul_add, Matrix.trace_add, hRQ, hQR,
        add_zero, zero_add]

/-- The normal error of a finite change of symmetric projectors is exactly
quadratic in that change, by the existing arbitrary-ring Peirce identity. -/
theorem sub_tangentProjection_sub_idempotents_eq {P Q : Mat}
    (hP : P * P = P) (hQ : Q * Q = Q) (hPs : P.IsSymm) (hQs : Q.IsSymm) :
    (Q - P) - tangentProjection P (Q - P) =
      (1 - 2 • P) * ((Q - P) * (Q - P)) := by
  rw [tangentProjection_apply, symmetrize_of_isSymm (hQs.sub hPs)]
  exact sub_oddPart_sub_idempotents_eq hP hQ

/-- A finite idempotent secant can be a symmetric tangent direction only when
it is zero. Symmetry of the secant follows from membership in the tangent
submodule; the idempotents themselves need not be symmetric for this criterion. -/
theorem sub_mem_tangentSubspace_iff_eq {P Q : Mat}
    (hP : P * P = P) (hQ : Q * Q = Q) :
    Q - P ∈ tangentSubspace P ↔ Q = P := by
  constructor
  · intro h
    have hsq := (sub_idempotents_tangent_iff_sq_eq_zero hP hQ).mp h.2
    have hz : (Q - P)ᵀ * (Q - P) = 0 := by rw [h.1.eq, hsq]
    have hz' : (Q - P)ᴴ * (Q - P) = 0 := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hz
    exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz')
  · intro h
    subst Q
    simp

end InfoGeometry.Geometry.RealGrassmannTangent
