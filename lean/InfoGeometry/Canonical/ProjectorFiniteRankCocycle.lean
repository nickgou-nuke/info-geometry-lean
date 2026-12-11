/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiniteRankTrace
import InfoGeometry.Canonical.ProjectorCompressionCurvature
import InfoGeometry.External.Virasoro.LieCohomologySmallDegree
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.LinearCombination
set_option autoImplicit false

/-!
# From projector commutators to an actual Lie two-cocycle

The representation is an actual native `LieHom`.  The only restrictedness
hypothesis is that `[P,ρ(X)]` has finite rank.  The trace is constructed by
tensor contraction in `FiniteRankTrace`, including in infinite dimensions;
its cyclicity is proved there, rather than supplied as a field.

In finite dimension the resulting cocycle is the coboundary of
`X ↦ -trace(P * ρ(X))`, for the existing Virasoro owner's positive-boundary
convention.  The infinite-dimensional construction does not assert that every
restricted representation has a nonzero cohomology class.
-/

noncomputable section

open LinearMap Module
open InfoGeometry.Algebra.FiniteRankTrace
open InfoGeometry.Canonical.ProjectorCompressionCurvature

namespace InfoGeometry.Canonical.ProjectorFiniteRankCocycle

universe u v

variable {K L : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [LieRing L] [LieAlgebra K L]

local instance : LieRing (Module.End K V) := LieRing.ofAssociativeRing

/-- Operator-valued compression curvature is bilinear in the Lie algebra inputs. -/
def curvatureBilin (P : Module.End K V) (ρ : L →ₗ⁅K⁆ Module.End K V) :
    L →ₗ[K] L →ₗ[K] Module.End K V :=
  LinearMap.mk₂ K (fun x y => curvature P (ρ x) (ρ y))
    (by
      intro x y z
      simp [curvature, compress, Ring.lie_def]
      noncomm_ring)
    (by
      intro a x y
      simp [curvature, compress, smul_lie]
      rw [smul_sub])
    (by
      intro x y z
      simp [curvature, compress, Ring.lie_def]
      noncomm_ring)
    (by
      intro a x y
      simp [curvature, compress, lie_smul]
      rw [smul_sub])

theorem curvature_mem (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) (x y : L) :
    curvature P (ρ x) (ρ y) ∈ finiteRankEnd K V := by
  rw [curvature_eq_double_commutator P (ρ x) (ρ y) hP]
  apply mul_mem_right K V P
  apply mul_mem_left K V P
  exact (finiteRankEnd K V).sub_mem
    (mul_mem_right K V ⁅P, ρ y⁆ (hfinite x))
    (mul_mem_left K V ⁅P, ρ y⁆ (hfinite x))

/-- Curvature with its proved finite-rank membership. -/
def finiteCurvatureBilin (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) :
    L →ₗ[K] L →ₗ[K] finiteRankEnd K V where
  toFun x :=
    { toFun := fun y => ⟨curvature P (ρ x) (ρ y), curvature_mem P hP ρ hfinite x y⟩
      map_add' := fun y z => Subtype.ext ((curvatureBilin P ρ x).map_add y z)
      map_smul' := fun a y => Subtype.ext ((curvatureBilin P ρ x).map_smul a y) }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun f : L →ₗ[K] Module.End K V => f z)
      ((curvatureBilin P ρ).map_add x y)
  map_smul' := by
    intro a x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact congrArg (fun f : L →ₗ[K] Module.End K V => f y)
      ((curvatureBilin P ρ).map_smul a x)

@[simp] theorem finiteCurvatureBilin_coe (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) (x y : L) :
    (finiteCurvatureBilin P hP ρ hfinite x y : Module.End K V) =
      curvature P (ρ x) (ρ y) := rfl

/-- The scalar bilinear form obtained from the constructed finite-rank trace. -/
def cocycleBilin (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) : L →ₗ[K] L →ₗ[K] K :=
  LinearMap.compr₂ (finiteCurvatureBilin P hP ρ hfinite)
    (InfoGeometry.Algebra.FiniteRankTrace.trace K V)

theorem cocycleBilin_self (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) (x : L) :
    cocycleBilin P hP ρ hfinite x x = 0 := by
  have h : finiteCurvatureBilin P hP ρ hfinite x x = 0 := by
    apply Subtype.ext
    exact curvature_self P (ρ x)
  change InfoGeometry.Algebra.FiniteRankTrace.trace K V
    (finiteCurvatureBilin P hP ρ hfinite x x) = 0
  rw [h, map_zero]

theorem cocycleBilin_skew (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) (x y : L) :
    cocycleBilin P hP ρ hfinite x y = -cocycleBilin P hP ρ hfinite y x := by
  have h : finiteCurvatureBilin P hP ρ hfinite x y =
      -finiteCurvatureBilin P hP ρ hfinite y x :=
    Subtype.ext (curvature_skew P (ρ x) (ρ y))
  change InfoGeometry.Algebra.FiniteRankTrace.trace K V
      (finiteCurvatureBilin P hP ρ hfinite x y) =
    -InfoGeometry.Algebra.FiniteRankTrace.trace K V
      (finiteCurvatureBilin P hP ρ hfinite y x)
  rw [h, map_neg]

/-- Taking the actual finite-rank trace of Bianchi gives the cocycle identity. -/
theorem cocycleBilin_cyclic (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) (x y z : L) :
    cocycleBilin P hP ρ hfinite ⁅x, y⁆ z +
      cocycleBilin P hP ρ hfinite ⁅y, z⁆ x +
      cocycleBilin P hP ρ hfinite ⁅z, x⁆ y = 0 := by
  let κ := finiteCurvatureBilin P hP ρ hfinite
  let tr := InfoGeometry.Algebra.FiniteRankTrace.trace K V
  have hoperator : κ ⁅x, y⁆ z + κ ⁅y, z⁆ x + κ ⁅z, x⁆ y =
      -((mulRight K V (compress P (ρ z)) (κ x y) -
          mulLeft K V (compress P (ρ z)) (κ x y)) +
        (mulRight K V (compress P (ρ x)) (κ y z) -
          mulLeft K V (compress P (ρ x)) (κ y z)) +
        (mulRight K V (compress P (ρ y)) (κ z x) -
          mulLeft K V (compress P (ρ y)) (κ z x))) := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub,
      mulLeft_coe, mulRight_coe, finiteCurvatureBilin_coe, κ]
    rw [ρ.map_lie, ρ.map_lie, ρ.map_lie]
    exact bianchi P (ρ x) (ρ y) (ρ z)
  have hzero (a : Module.End K V) (b : finiteRankEnd K V) :
      tr (mulRight K V a b - mulLeft K V a b) = 0 := by
    dsimp [tr]
    rw [map_sub, ← InfoGeometry.Algebra.FiniteRankTrace.trace_mul_comm K V a b, sub_self]
  have h := congrArg tr hoperator
  simp only [map_add, map_neg, hzero, add_zero, neg_zero] at h
  simpa [cocycleBilin, κ, tr] using h

/-- The universal restricted-projector construction, on the actual Lie representation. -/
def compressionCocycle (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) :
    VirasoroProject.LieTwoCocycle K L K where
  toBilin := cocycleBilin P hP ρ hfinite
  self' := cocycleBilin_self P hP ρ hfinite
  leibniz' x y z := by
    have h := cocycleBilin_cyclic P hP ρ hfinite x y z
    have h1 := cocycleBilin_skew P hP ρ hfinite ⁅y, z⁆ x
    have h2 := cocycleBilin_skew P hP ρ hfinite ⁅z, x⁆ y
    rw [h1, h2] at h
    have hzx : ⁅z, x⁆ = -⁅x, z⁆ := (lie_skew z x).symm
    rw [hzx, map_neg, neg_neg] at h
    linear_combination -h

/-- A commuting representation has identically zero compression cocycle. -/
theorem compressionCocycle_eq_zero_of_commute (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V)
    (hcomm : ∀ x, Commute P (ρ x)) : compressionCocycle P hP ρ hfinite = 0 := by
  ext x y
  have h : finiteCurvatureBilin P hP ρ hfinite x y = 0 :=
    Subtype.ext (curvature_zero_of_commute P (ρ x) (ρ y) hP (hcomm x))
  change InfoGeometry.Algebra.FiniteRankTrace.trace K V
    (finiteCurvatureBilin P hP ρ hfinite x y) = 0
  rw [h, map_zero]

/-- A computed primitive, with the sign dictated by the owner's boundary convention. -/
def finitePrimitive [FiniteDimensional K V] (P : Module.End K V)
    (ρ : L →ₗ⁅K⁆ Module.End K V) : VirasoroProject.LieOneCochain K L K where
  toLinearMap :=
    { toFun := fun x => -LinearMap.trace K V (P * ρ x)
      map_add' := by intros; simp [mul_add, add_comm]
      map_smul' := by intros; simp [mul_smul_comm] }

theorem compressionCocycle_eq_bdry [FiniteDimensional K V]
    (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) :
    compressionCocycle P hP ρ hfinite = (finitePrimitive P ρ).bdry := by
  ext x y
  change InfoGeometry.Algebra.FiniteRankTrace.trace K V
      (finiteCurvatureBilin P hP ρ hfinite x y) =
    -LinearMap.trace K V (P * ρ ⁅x, y⁆)
  rw [trace_eq_native, finiteCurvatureBilin_coe, curvature, map_sub,
    LinearMap.trace_lie, zero_sub, ρ.map_lie]
  congr 1
  change LinearMap.trace K V (P * ⁅ρ x, ρ y⁆ * P) =
    LinearMap.trace K V (P * ⁅ρ x, ρ y⁆)
  rw [LinearMap.trace_mul_comm, ← mul_assoc, hP]

theorem finite_cohomologyClass_eq_zero [FiniteDimensional K V]
    (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V) :
    (compressionCocycle P hP ρ hfinite).cohomologyClass = 0 := by
  rw [compressionCocycle_eq_bdry]
  change VirasoroProject.LieTwoCocycle.toLieTwoCohomology K L K
    ((finitePrimitive P ρ).bdry) = 0
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact LinearMap.mem_range.mpr ⟨finitePrimitive P ρ, rfl⟩

end InfoGeometry.Canonical.ProjectorFiniteRankCocycle

#print axioms InfoGeometry.Canonical.ProjectorFiniteRankCocycle.compressionCocycle_eq_bdry
#print axioms InfoGeometry.Canonical.ProjectorFiniteRankCocycle.finite_cohomologyClass_eq_zero
