/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ProjectorFiniteRankCocycle
import InfoGeometry.Algebra.FiniteRankTrace
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Dimension.Finite
set_option autoImplicit false

/-!
# Exactness for a finite-rank polarization on an arbitrary carrier

An idempotent `P` of finite rank has an actual finite-rank compression
`P * ρ(X) * P`, even when the ambient vector space is infinite-dimensional.
The tensor-contraction trace is cyclic with an arbitrary ambient factor.
Consequently the compression cocycle is the coboundary of the computed
one-cochain `X ↦ -trace(P * ρ(X))`.

Finite-dimensional image is sufficient, not necessary. The identity
polarization commutes with every representation and gives the zero cocycle.
On the explicit carrier `ℕ →₀ ℚ` its image is infinite-dimensional.
No trace law, primitive equation, or cohomology equality is supplied as a
hypothesis field, and no ambient infinite-dimensional `LinearMap.trace` is used.
-/

noncomputable section

namespace InfoGeometry.Canonical.FinitePolarizationExactness

open LinearMap Module
open InfoGeometry.Algebra.FiniteRankTrace
open InfoGeometry.Canonical.ProjectorCompressionCurvature
open InfoGeometry.Canonical.ProjectorFiniteRankCocycle

universe u v

variable {K L : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
  [LieRing L] [LieAlgebra K L]

local instance : LieRing (Module.End K V) := LieRing.ofAssociativeRing

/-- Finite rank of the polarization itself supplies restrictedness. -/
theorem commutator_mem (Pfr : finiteRankEnd K V) (X : Module.End K V) :
    ⁅(Pfr : Module.End K V), X⁆ ∈ finiteRankEnd K V := by
  change (Pfr : Module.End K V) * X - X * (Pfr : Module.End K V) ∈ _
  exact (finiteRankEnd K V).sub_mem
    (mul_mem_right K V X Pfr.property) (mul_mem_left K V X Pfr.property)

theorem finiteRank_restricted (Pfr : finiteRankEnd K V)
    (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∀ x, ⁅(Pfr : Module.End K V), ρ x⁆ ∈ finiteRankEnd K V :=
  fun x => commutator_mem Pfr (ρ x)

/-- The actual compressed endomorphism, with its constructed finite-rank membership. -/
def finiteCompression (Pfr : finiteRankEnd K V) (X : Module.End K V) :
    finiteRankEnd K V :=
  mulRight K V (Pfr : Module.End K V) (mulRight K V X Pfr)

@[simp] theorem finiteCompression_coe (Pfr : finiteRankEnd K V) (X : Module.End K V) :
    (finiteCompression Pfr X : Module.End K V) =
      compress (Pfr : Module.End K V) X := by
  simp only [finiteCompression, mulRight_coe, compress]

/-- Cyclicity removes the final projector using its actual idempotence law. -/
theorem trace_finiteCompression (Pfr : finiteRankEnd K V)
    (hP : (Pfr : Module.End K V) * (Pfr : Module.End K V) = Pfr)
    (X : Module.End K V) :
    InfoGeometry.Algebra.FiniteRankTrace.trace K V (finiteCompression Pfr X) =
      InfoGeometry.Algebra.FiniteRankTrace.trace K V (mulRight K V X Pfr) := by
  have h : mulLeft K V (Pfr : Module.End K V) (mulRight K V X Pfr) =
      mulRight K V X Pfr := by
    apply Subtype.ext
    simp only [mulLeft_coe, mulRight_coe]
    rw [← mul_assoc, hP]
  unfold finiteCompression
  rw [← trace_mul_comm K V (Pfr : Module.End K V) (mulRight K V X Pfr), h]

/-- Right multiplication of one fixed finite-rank operator is linear in the
represented Lie algebra input. -/
def finiteRightAction (Pfr : finiteRankEnd K V) (ρ : L →ₗ⁅K⁆ Module.End K V) :
    L →ₗ[K] finiteRankEnd K V where
  toFun x := mulRight K V (ρ x) Pfr
  map_add' x y := by
    apply Subtype.ext
    simp only [mulRight_coe, Submodule.coe_add, map_add, mul_add]
  map_smul' c x := by
    apply Subtype.ext
    simp only [mulRight_coe, Submodule.coe_smul, map_smul, mul_smul_comm,
      RingHom.id_apply]

/-- The primitive is computed from the already constructed finite-rank trace. -/
def finiteRankPrimitive (Pfr : finiteRankEnd K V)
    (ρ : L →ₗ⁅K⁆ Module.End K V) : VirasoroProject.LieOneCochain K L K where
  toLinearMap :=
    -((InfoGeometry.Algebra.FiniteRankTrace.trace K V).comp (finiteRightAction Pfr ρ))

@[simp] theorem finiteRankPrimitive_apply (Pfr : finiteRankEnd K V)
    (ρ : L →ₗ⁅K⁆ Module.End K V) (x : L) :
    finiteRankPrimitive Pfr ρ x =
      -InfoGeometry.Algebra.FiniteRankTrace.trace K V (mulRight K V (ρ x) Pfr) := rfl

/-- Finite-rank polarization suffices for exactness, with no finite-dimensional
ambient-space assumption. -/
theorem compressionCocycle_eq_bdry_of_finiteRank (Pfr : finiteRankEnd K V)
    (hP : (Pfr : Module.End K V) * (Pfr : Module.End K V) = Pfr)
    (ρ : L →ₗ⁅K⁆ Module.End K V) :
    compressionCocycle (Pfr : Module.End K V) hP ρ (finiteRank_restricted Pfr ρ) =
      (finiteRankPrimitive Pfr ρ).bdry := by
  ext x y
  have hcurvature :
      finiteCurvatureBilin (Pfr : Module.End K V) hP ρ
          (finiteRank_restricted Pfr ρ) x y =
        (mulLeft K V (compress (Pfr : Module.End K V) (ρ x))
            (finiteCompression Pfr (ρ y)) -
          mulRight K V (compress (Pfr : Module.End K V) (ρ x))
            (finiteCompression Pfr (ρ y))) -
          finiteCompression Pfr (ρ ⁅x, y⁆) := by
    apply Subtype.ext
    simp only [finiteCurvatureBilin_coe, Submodule.coe_sub,
      mulLeft_coe, mulRight_coe, finiteCompression_coe, curvature, Ring.lie_def]
    rw [ρ.map_lie, Ring.lie_def]
  change InfoGeometry.Algebra.FiniteRankTrace.trace K V
      (finiteCurvatureBilin (Pfr : Module.End K V) hP ρ
        (finiteRank_restricted Pfr ρ) x y) =
    -InfoGeometry.Algebra.FiniteRankTrace.trace K V (mulRight K V (ρ ⁅x, y⁆) Pfr)
  rw [hcurvature, map_sub, trace_commutator, zero_sub, trace_finiteCompression Pfr hP]

theorem finiteRank_cohomologyClass_eq_zero (Pfr : finiteRankEnd K V)
    (hP : (Pfr : Module.End K V) * (Pfr : Module.End K V) = Pfr)
    (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (compressionCocycle (Pfr : Module.End K V) hP ρ
      (finiteRank_restricted Pfr ρ)).cohomologyClass = 0 := by
  rw [compressionCocycle_eq_bdry_of_finiteRank]
  change VirasoroProject.LieTwoCocycle.toLieTwoCohomology K L K
    ((finiteRankPrimitive Pfr ρ).bdry) = 0
  apply (Submodule.Quotient.mk_eq_zero _).2
  exact LinearMap.mem_range.mpr ⟨finiteRankPrimitive Pfr ρ, rfl⟩

/-- The finite-image formulation has the same computed primitive; the finite-rank
certificate is supplied by the existing equivalence with finite-dimensional range. -/
theorem compressionCocycle_eq_bdry_of_finiteImage (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V)
    (hImage : FiniteDimensional K (LinearMap.range P)) :
    compressionCocycle P hP ρ hfinite =
      (finiteRankPrimitive
        ⟨P, (mem_iff_finiteDimensional_range K V P).mpr hImage⟩ ρ).bdry := by
  exact compressionCocycle_eq_bdry_of_finiteRank
    ⟨P, (mem_iff_finiteDimensional_range K V P).mpr hImage⟩ hP ρ

/-- Native finite-dimensionality of the image supplies the finite-rank
certificate; a previously chosen restrictedness proof is immaterial. -/
theorem finiteImage_cohomologyClass_eq_zero (P : Module.End K V) (hP : P * P = P)
    (ρ : L →ₗ⁅K⁆ Module.End K V)
    (hfinite : ∀ x, ⁅P, ρ x⁆ ∈ finiteRankEnd K V)
    (hImage : FiniteDimensional K (LinearMap.range P)) :
    (compressionCocycle P hP ρ hfinite).cohomologyClass = 0 := by
  let Pfr : finiteRankEnd K V :=
    ⟨P, (mem_iff_finiteDimensional_range K V P).mpr hImage⟩
  exact finiteRank_cohomologyClass_eq_zero Pfr hP ρ

/-- The identity polarization is restricted for every actual representation. -/
theorem identity_restricted (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∀ x, ⁅(1 : Module.End K V), ρ x⁆ ∈ finiteRankEnd K V := by
  intro x
  simp only [Ring.lie_def, one_mul, mul_one, sub_self]
  exact (finiteRankEnd K V).zero_mem

/-- No dimension hypothesis is needed: the identity commutes with every
represented operator and has zero compression curvature. -/
theorem identity_compressionCocycle_eq_zero (ρ : L →ₗ⁅K⁆ Module.End K V) :
    compressionCocycle (1 : Module.End K V) (by simp) ρ (identity_restricted ρ) = 0 := by
  apply compressionCocycle_eq_zero_of_commute
  intro x
  change (1 : Module.End K V) * ρ x = ρ x * 1
  simp

theorem identity_cohomologyClass_eq_zero (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (compressionCocycle (1 : Module.End K V) (by simp) ρ
      (identity_restricted ρ)).cohomologyClass = 0 := by
  rw [identity_compressionCocycle_eq_zero]
  change VirasoroProject.LieTwoCocycle.toLieTwoCohomology K L K 0 = 0
  exact map_zero _

/-- The identity's image has the same dimension obstruction as its ambient carrier. -/
theorem identity_range_not_finiteDimensional (hInfinite : ¬FiniteDimensional K V) :
    ¬FiniteDimensional K (LinearMap.range (1 : Module.End K V)) := by
  intro hRange
  have hTop : FiniteDimensional K (⊤ : Submodule K V) := by
    have hrange : LinearMap.range (1 : Module.End K V) = (⊤ : Submodule K V) := by
      rw [Module.End.one_eq_id, LinearMap.range_id]
    rw [← hrange]
    exact hRange
  letI := hTop
  exact hInfinite (FiniteDimensional.of_surjective
    (Submodule.topEquiv : (⊤ : Submodule K V) ≃ₗ[K] V).toLinearMap
    Submodule.topEquiv.surjective)

/-- An explicit infinite-dimensional algebraic carrier for the counterexample. -/
theorem finsuppNat_not_finiteDimensional : ¬FiniteDimensional ℚ (ℕ →₀ ℚ) := by
  intro h
  rcases Module.finite_finsupp_self_iff.mp h with hRat | hNat
  · exact (zero_ne_one : (0 : ℚ) ≠ 1) (@Subsingleton.elim ℚ hRat 0 1)
  · exact Infinite.not_finite hNat

/-- Infinite-dimensional image does not force a nontrivial cocycle: the
identity on the explicit infinite algebraic sea is a counterexample for every
representation on that carrier. -/
theorem infiniteImage_identity_counterexample
    {L₀ : Type} [LieRing L₀] [LieAlgebra ℚ L₀]
    (ρ : L₀ →ₗ⁅ℚ⁆ Module.End ℚ (ℕ →₀ ℚ)) :
    ¬FiniteDimensional ℚ (LinearMap.range (1 : Module.End ℚ (ℕ →₀ ℚ))) ∧
      compressionCocycle (1 : Module.End ℚ (ℕ →₀ ℚ)) (by simp) ρ
        (identity_restricted ρ) = 0 := by
  refine ⟨identity_range_not_finiteDimensional finsuppNat_not_finiteDimensional, ?_⟩
  exact identity_compressionCocycle_eq_zero ρ

end InfoGeometry.Canonical.FinitePolarizationExactness

#print axioms InfoGeometry.Canonical.FinitePolarizationExactness.compressionCocycle_eq_bdry_of_finiteRank
#print axioms InfoGeometry.Canonical.FinitePolarizationExactness.infiniteImage_identity_counterexample
