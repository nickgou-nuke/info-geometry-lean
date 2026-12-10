/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Core.IdempotentCartan
import InfoGeometry.Core.IdempotentTangent
import InfoGeometry.Canonical.RealLieJordanGeometry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Real symmetric Grassmann tangent projection from the existing Peirce operation

For a symmetric idempotent `P`, the native real submodule of symmetric solutions
of `P * H + H * P = H` is the range of `oddPart P` after symmetrization.
The residual is orthogonal to that submodule for the Frobenius trace pairing,
and the resulting decomposition satisfies the exact Pythagoras identity.
It also provides compressed-corner and trace constraints for tangent directions,
and the extrinsic commutator-corrected Hessian formula, tangent-space closure,
and conditional Frobenius self-adjointness theorem.

Source comparison: `google-deepmind/formal-papers`, revision
`c28811be418dce558b225fd513bc3756df808472`,
`PaperLib/Geometry/Manifold/GrassmannProjector.lean`. The construction here
uses the existing repository Peirce owners and the pinned native Mathlib API;
it introduces no PaperLib dependency or alternative matrix module instance.
The tangent carrier is algebraic; no manifold chart or manifold tangent-bundle
identification is asserted here. The Hessian statement is extrinsic: it uses the
actual Fréchet derivative of an ambient gradient extension, not an intrinsic
manifold connection.
-/

noncomputable section

namespace InfoGeometry.Geometry.RealGrassmannTangent

open InfoGeometry.Core.IdempotentCartan
open InfoGeometry.Core.PeirceDecomposition
open InfoGeometry.Core.PeirceTangent
open scoped InfoGeometry.Canonical.RealLieJordanGeometry
open scoped InnerProductSpace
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

/-- Idempotent compression vanishes on a tangent direction. -/
theorem mul_tangent_mul_eq_zero {P H : Mat} (hP : P * P = P)
    (hH : H ∈ tangentSubspace P) : P * H * P = 0 := by
  have htwo : (2 : ℝ) • (P * H * P) = P * H * P := by
    calc
      (2 : ℝ) • (P * H * P) = (P * P) * H * P + P * H * (P * P) := by
        rw [two_smul, hP]
      _ = P * (P * H + H * P) * P := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = P * H * P := by rw [hH.2]
  ext i j
  have hij := congrArg (fun M : Mat => M i j) htwo
  simp only [Matrix.smul_apply, smul_eq_mul] at hij
  have hzero : (1 : ℝ) * (P * H * P) i j = 0 := by
    calc
      (1 : ℝ) * (P * H * P) i j = 2 * (P * H * P) i j - (P * H * P) i j := by ring
      _ = 0 := sub_eq_zero.mpr hij
  simpa using hzero

/-- Every Grassmann tangent direction at an idempotent projector is traceless. -/
theorem trace_eq_zero_of_mem_tangentSubspace {P H : Mat} (hP : P * P = P)
    (hH : H ∈ tangentSubspace P) : Matrix.trace H = 0 := by
  have htr : Matrix.trace (P * H) = 0 := by
    calc
      Matrix.trace (P * H) = Matrix.trace (P * (P * H)) := by
        rw [← Matrix.mul_assoc, hP]
      _ = Matrix.trace (P * H * P) := by
        rw [Matrix.trace_mul_comm P (P * H), Matrix.mul_assoc]
      _ = 0 := by rw [mul_tangent_mul_eq_zero hP hH, Matrix.trace_zero]
  rw [← hH.2, Matrix.trace_add, htr, Matrix.trace_mul_comm H P, htr]
  simp

/-- Commutator with a symmetric reference projector, the `ad_P` used in the
extrinsic Grassmann Hessian formula. -/
def grassmannAd (P X : Mat) : Mat := P * X - X * P

/-- For idempotent `P`, one application of `ad_P` satisfies the tangent
linearized-idempotency equation. -/
theorem grassmannAd_tangent_equation {P X : Mat} (hP : P * P = P) :
    P * grassmannAd P X + grassmannAd P X * P = grassmannAd P X := by
  unfold grassmannAd
  calc
    P * (P * X - X * P) + (P * X - X * P) * P =
        (P * P) * X - P * X * P + P * X * P - X * (P * P) := by noncomm_ring
    _ = P * X - X * P := by rw [hP]; noncomm_ring

/-- If `P`, `G`, and `V` are symmetric, the double commutator
`ad_P (ad_G V)` is symmetric. -/
theorem grassmannAd_double_isSymm {P G V : Mat} (hP : P.IsSymm)
    (hG : G.IsSymm) (hV : V.IsSymm) : (grassmannAd P (grassmannAd G V)).IsSymm := by
  change (grassmannAd P (grassmannAd G V))ᵀ = grassmannAd P (grassmannAd G V)
  simp [grassmannAd, Matrix.transpose_sub, Matrix.transpose_mul, hP.eq, hG.eq, hV.eq]
  noncomm_ring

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

/-- Extrinsic Riemannian Hessian of a Grassmann-valued gradient field.
`DG V` is the ambient derivative of the Euclidean gradient in direction `V`;
the double commutator is the curvature/constraint correction. -/
def grassmannRiemannianHessian (P G : Mat) (DG : Mat → Mat) (V : Mat) : Mat :=
  tangentProjection P (DG V) - grassmannAd P (grassmannAd (symmetrize G) V)

@[simp] theorem grassmannRiemannianHessian_apply (P G : Mat) (DG : Mat → Mat) (V : Mat) :
    grassmannRiemannianHessian P G DG V =
      tangentProjection P (DG V) - grassmannAd P (grassmannAd (symmetrize G) V) := rfl

/-- Under the symmetric-projector hypotheses, the extrinsic Riemannian Hessian
lands in the algebraic tangent subspace. -/
theorem grassmannRiemannianHessian_mem_tangentSubspace {P G V : Mat}
    (hP : P * P = P) (hPs : P.IsSymm) (hV : V.IsSymm)
    (DG : Mat → Mat) :
    grassmannRiemannianHessian P G DG V ∈ tangentSubspace P := by
  refine Submodule.sub_mem _ (tangentProjection_mem hP hPs (DG V)) ?_
  exact ⟨grassmannAd_double_isSymm hPs (symmetrize_isSymm G) hV,
    grassmannAd_tangent_equation hP⟩

/-- Derivative-generated extrinsic Grassmann Hessian of a differentiable
ambient gradient field. `fderiv` is the actual derivative of the field, not
an arbitrary linear map parameter. -/
def grassmannHessianOfGradientField (grad : Mat → Mat) (P V : Mat) : Mat :=
  grassmannRiemannianHessian P (grad P) (fun W => fderiv ℝ grad P W) V

/-- Expanding the derivative-generated Hessian gives the tangent projection
of the gradient derivative and the double-commutator constraint correction. -/
theorem grassmannHessianOfGradientField_eq {grad : Mat → Mat} {P V : Mat}
    {DG : Mat →L[ℝ] Mat} (hgrad : HasFDerivAt grad DG P) :
    grassmannHessianOfGradientField grad P V =
      tangentProjection P (DG V) -
        grassmannAd P (grassmannAd (symmetrize (grad P)) V) := by
  rw [grassmannHessianOfGradientField, grassmannRiemannianHessian_apply,
    ← hgrad.fderiv]

/-- The derivative-generated Hessian lands in the algebraic tangent subspace
for symmetric projector data and a symmetric direction. -/
theorem grassmannHessianOfGradientField_mem_tangentSubspace {grad : Mat → Mat}
    {P V : Mat} (hP : P * P = P) (hPs : P.IsSymm) (hV : V.IsSymm) :
    grassmannHessianOfGradientField grad P V ∈ tangentSubspace P := by
  exact grassmannRiemannianHessian_mem_tangentSubspace hP hPs hV
    (fun W => fderiv ℝ grad P W)

/-- The Riemannian Hessian is self-adjoint on tangent directions when the
ambient derivative `DG` is self-adjoint for the Frobenius trace pairing. -/
theorem grassmannRiemannianHessian_symmetric {P G : Mat} (hP : P * P = P)
    (hPs : P.IsSymm) (DG : Mat → Mat)
    (hDG : ∀ A B : Mat, Matrix.trace (Aᵀ * DG B) = Matrix.trace ((DG A)ᵀ * B))
    {A B : Mat} (hA : A ∈ tangentSubspace P) (hB : B ∈ tangentSubspace P) :
    Matrix.trace (Aᵀ * grassmannRiemannianHessian P G DG B) =
      Matrix.trace ((grassmannRiemannianHessian P G DG A)ᵀ * B) := by
  have htraceFlip (X Y : Mat) :
      Matrix.trace (Xᵀ * Y) = Matrix.trace (Yᵀ * X) := by
    calc
      Matrix.trace (Xᵀ * Y) = Matrix.trace ((Xᵀ * Y)ᵀ) :=
        (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Yᵀ * X) := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have h1 : Matrix.trace (Aᵀ * tangentProjection P (DG B)) =
      Matrix.trace ((tangentProjection P (DG A))ᵀ * B) := by
    rw [htraceFlip A (tangentProjection P (DG B)),
      tangentProjection_trace_pairing hP hPs hA (DG B),
      htraceFlip (DG B) A, hDG A B,
      ← tangentProjection_trace_pairing hP hPs hB (DG A)]
  have hcomm : ∀ X Y : Mat, X ∈ tangentSubspace P → Y ∈ tangentSubspace P →
      P * X * Y = X * Y * P := by
    intro X Y hX hY
    calc
      P * X * Y = (X - X * P) * Y := by
        rw [eq_sub_of_add_eq hX.2]
      _ = X * Y - X * (Y - Y * P) := by
        rw [Matrix.sub_mul, Matrix.mul_assoc, eq_sub_of_add_eq hY.2]
      _ = X * Y * P := by
        rw [Matrix.mul_sub, Matrix.mul_assoc, sub_sub_cancel]
  have h2 : Matrix.trace (Aᵀ * grassmannAd P (grassmannAd (symmetrize G) B)) =
      Matrix.trace ((grassmannAd P (grassmannAd (symmetrize G) A))ᵀ * B) := by
    have hKA := grassmannAd_double_isSymm hPs (symmetrize_isSymm G) hA.1
    have hKB := grassmannAd_double_isSymm hPs (symmetrize_isSymm G) hB.1
    let S := symmetrize G
    have hinner : ⟪A, grassmannAd P (grassmannAd S B)⟫_ℝ =
        ⟪grassmannAd P (grassmannAd S A), B⟫_ℝ := by
      rw [real_inner_comm B,
        InfoGeometry.Canonical.RealLieJordanGeometry.inner_eq_trace_transpose_mul,
        InfoGeometry.Canonical.RealLieJordanGeometry.inner_eq_trace_transpose_mul,
        hA.1.eq, hB.1.eq]
      simp only [grassmannAd, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]
      have htr : ∀ X Y : Mat,
          Matrix.trace (X * (P * (S * Y))) = Matrix.trace (S * (Y * X * P)) ∧
          Matrix.trace (X * (P * (Y * S))) = Matrix.trace (S * (X * P * Y)) ∧
          Matrix.trace (X * (S * Y * P)) = Matrix.trace (S * (Y * P * X)) ∧
          Matrix.trace (X * (Y * S * P)) = Matrix.trace (S * (P * X * Y)) := by
        intro X Y
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [← Matrix.mul_assoc X P, Matrix.trace_mul_comm (X * P)]
          simp only [Matrix.mul_assoc]
        · rw [← Matrix.mul_assoc X P, ← Matrix.mul_assoc (X * P), Matrix.trace_mul_comm _ S]
        · rw [Matrix.trace_mul_comm X]
          simp only [Matrix.mul_assoc]
        · rw [Matrix.trace_mul_comm X, Matrix.mul_assoc _ P X, Matrix.mul_assoc Y S,
            Matrix.trace_mul_comm Y]
          simp only [Matrix.mul_assoc]
      obtain ⟨ht1, ht2, ht3, ht4⟩ := htr A B
      obtain ⟨hs1, hs2, hs3, hs4⟩ := htr B A
      rw [ht1, ht2, ht3, ht4, hs1, hs2, hs3, hs4,
        hcomm A B hA hB, hcomm B A hB hA]
      ring
    rw [← InfoGeometry.Canonical.RealLieJordanGeometry.inner_eq_trace_transpose_mul,
      ← InfoGeometry.Canonical.RealLieJordanGeometry.inner_eq_trace_transpose_mul]
    exact hinner
  change Matrix.trace (Aᵀ *
      (tangentProjection P (DG B) - grassmannAd P (grassmannAd (symmetrize G) B))) =
    Matrix.trace
      ((tangentProjection P (DG A) - grassmannAd P (grassmannAd (symmetrize G) A))ᵀ * B)
  rw [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    Matrix.trace_sub, h1]
  have h2' : Matrix.trace (Aᵀ * grassmannAd P
      (grassmannAd (symmetrize G) B)) =
      Matrix.trace ((grassmannAd P (grassmannAd (symmetrize G) A))ᵀ * B) := by
    exact h2
  rw [h2']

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

/-! ## Fixed-rank projector carrier

The tangent equations above apply at every symmetric idempotent.  The
Grassmannian itself is the fixed-rank locus; keeping this carrier explicit
separates the rank constraint from the ambient algebraic tangent equation.
-/

/-- The real rank-`r` orthogonal projector locus in `n` dimensions. -/
def grassmannProjectorSet (n r : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {P | P.IsSymm ∧ P * P = P ∧ P.rank = r}

/-- The standard coordinate projector onto the first `r` coordinates. -/
def standardGrassmannProjector (n r : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if (i : ℕ) < r then 1 else 0

theorem standardGrassmannProjector_isSymm (n r : ℕ) :
    (standardGrassmannProjector n r).IsSymm := Matrix.isSymm_diagonal _

theorem standardGrassmannProjector_idempotent (n r : ℕ) :
    standardGrassmannProjector n r * standardGrassmannProjector n r =
      standardGrassmannProjector n r := by
  rw [standardGrassmannProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases hi : (i : ℕ) < r <;> simp [hi]

private lemma card_fin_filter_lt {n r : ℕ} (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r)).card = r := by
  have hset : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) =
      Finset.univ.image (Fin.castLE hr) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩,
      fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
  rw [hset, Finset.card_image_of_injective _ (Fin.castLE_injective hr),
    Finset.card_univ, Fintype.card_fin]

/-- The standard coordinate projector has rank `r` when `r ≤ n`. -/
theorem standardGrassmannProjector_rank {n r : ℕ} (hr : r ≤ n) :
    (standardGrassmannProjector n r).rank = r := by
  rw [standardGrassmannProjector, Matrix.rank_diagonal, Fintype.card_subtype]
  have hset : Finset.univ.filter
      (fun i : Fin n ↦ (if (i : ℕ) < r then (1 : ℝ) else 0) ≠ 0) =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < r) := by
    ext i
    simp
  rw [hset, card_fin_filter_lt hr]

/-- A standard point inhabits the rank-constrained projector carrier. -/
theorem standardGrassmannProjector_mem {n r : ℕ} (hr : r ≤ n) :
    standardGrassmannProjector n r ∈ grassmannProjectorSet n r :=
  ⟨standardGrassmannProjector_isSymm n r,
    standardGrassmannProjector_idempotent n r,
    standardGrassmannProjector_rank hr⟩

end InfoGeometry.Geometry.RealGrassmannTangent
