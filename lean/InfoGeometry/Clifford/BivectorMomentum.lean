/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Geometry.QuadraticLieMomentum
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic

/-!
# From the Clifford relation to the momentum of the bivector Lie algebra

The polar form here is twice the associated symmetric form. The vector action
generalizes the split-signature calculation in Cl55BivectorVectorRepresentation.
All statements allow a degenerate Q. No identification with the full
orthogonal Lie algebra or integration to a Spin group is required.
-/

noncomputable section

namespace InfoGeometry.Clifford.BivectorMomentum

open CliffordAlgebra
open InfoGeometry.Geometry.QuadraticLieMomentum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- Antisymmetric part of the product of two Clifford generators. -/
def blade (u v : V) : CliffordAlgebra Q := (1 / 2 : ℝ) • ⁅ι Q u, ι Q v⁆

theorem product_split (u v : V) :
    ι Q u * ι Q v =
      (1 / 2 : ℝ) • algebraMap ℝ _ (QuadraticMap.polar Q u v) + blade Q u v := by
  rw [← ι_mul_ι_add_swap, blade, Ring.lie_def]
  module

/-- Infinitesimal orthogonal action with the normalization fixed by `blade`. -/
def vectorAction (u v w : V) : V :=
  QuadraticMap.polar Q v w • u - QuadraticMap.polar Q u w • v

theorem blade_vector (u v w : V) :
    ⁅blade Q u v, ι Q w⁆ = ι Q (vectorAction Q u v w) := by
  have hc : ⁅ι Q u * ι Q v, ι Q w⁆ =
      ι Q u * (ι Q v * ι Q w + ι Q w * ι Q v) -
        (ι Q u * ι Q w + ι Q w * ι Q u) * ι Q v := by
    rw [Ring.lie_def]
    noncomm_ring
  rw [ι_mul_ι_add_swap, ι_mul_ι_add_swap,
    ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def] at hc
  rw [product_split, add_lie, smul_lie, Ring.lie_def (algebraMap ℝ _ _),
    Algebra.commutes, sub_self, smul_zero, zero_add] at hc
  rw [hc, vectorAction, map_sub, map_smul, map_smul]

theorem vectorAction_skew (u v x y : V) :
    QuadraticMap.polar Q (vectorAction Q u v x) y +
      QuadraticMap.polar Q x (vectorAction Q u v y) = 0 := by
  simp only [vectorAction, QuadraticMap.polar_sub_left, QuadraticMap.polar_sub_right,
    QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, smul_eq_mul]
  rw [QuadraticMap.polar_comm Q x u, QuadraticMap.polar_comm Q x v]
  ring

/-- The commutator acts on both slots of a blade. -/
theorem blade_bracket (u v x y : V) :
    ⁅blade Q u v, blade Q x y⁆ =
      blade Q (vectorAction Q u v x) y + blade Q x (vectorAction Q u v y) := by
  change ⁅blade Q u v, (1 / 2 : ℝ) • ⁅ι Q x, ι Q y⁆⁆ = _
  rw [lie_smul, leibniz_lie, blade_vector, blade_vector, smul_add]
  rfl

def bivectorSpace : Submodule ℝ (CliffordAlgebra Q) :=
  Submodule.span ℝ {b | ∃ u v, b = blade Q u v}

theorem blade_mem (u v : V) : blade Q u v ∈ bivectorSpace Q :=
  Submodule.subset_span ⟨u, v, rfl⟩

/-- The *linear* span is already closed under commutators. -/
theorem bracket_mem {a b : CliffordAlgebra Q} (ha : a ∈ bivectorSpace Q)
    (hb : b ∈ bivectorSpace Q) : ⁅a, b⁆ ∈ bivectorSpace Q := by
  unfold bivectorSpace at ha hb
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨u, v, rfl⟩ := ha
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨x, y, rfl⟩ := hb
      rw [blade_bracket]
      exact (bivectorSpace Q).add_mem (blade_mem Q _ _) (blade_mem Q _ _)
    | zero => rw [lie_zero]; exact (bivectorSpace Q).zero_mem
    | add _ _ _ _ hx hy => rw [lie_add]; exact (bivectorSpace Q).add_mem hx hy
    | smul c _ _ hx => rw [lie_smul]; exact (bivectorSpace Q).smul_mem c hx
  | zero => rw [zero_lie]; exact (bivectorSpace Q).zero_mem
  | add _ _ _ _ hx hy => rw [add_lie]; exact (bivectorSpace Q).add_mem hx hy
  | smul c _ _ hx => rw [smul_lie]; exact (bivectorSpace Q).smul_mem c hx

/-- Lie subalgebra constructed in the actual Clifford quotient. -/
def bivectors : LieSubalgebra ℝ (CliffordAlgebra Q) :=
  { bivectorSpace Q with lie_mem' := bracket_mem Q }

variable {S : Type*} [AddCommGroup S] [Module ℝ S]
variable (π : CliffordAlgebra Q →ₐ[ℝ] Module.End ℝ S)

/-- Restrict an algebra representation to the bivectors. -/
def spinAction : bivectors Q →ₗ⁅ℝ⁆ Module.End ℝ S :=
  π.toLieHom.comp (bivectors Q).incl

variable {ω : LinearMap.BilinForm ℝ S} {ε : ℝ}

/-- A uniform adjoint sign for the Clifford generators suffices. Both
self-adjoint and skew-adjoint gamma conventions give skew bivectors. -/
theorem spinAction_skew (hε : ε ^ 2 = 1)
    (hγ : ∀ u x y, ω (π (ι Q u) x) y = ε * ω x (π (ι Q u) y))
    (X : bivectors Q) : ω.IsSkewAdjoint (spinAction Q π X) := by
  have move (u v : V) (x y : S) :
      ω (π (ι Q u) (π (ι Q v) x)) y = ω x (π (ι Q v) (π (ι Q u) y)) := by
    rw [hγ, hγ, ← mul_assoc, ← sq, hε, one_mul]
  have hsub : bivectorSpace Q ≤ ω.skewAdjointSubmodule.comap π.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u, v, rfl⟩
    change π (blade Q u v) ∈ ω.skewAdjointSubmodule
    rw [LinearMap.mem_skewAdjointSubmodule]
    intro x y
    change ω (π (blade Q u v) x) y = ω x (-(π (blade Q u v) y))
    simp only [blade, Ring.lie_def, map_smul, map_sub, map_mul, LinearMap.smul_apply,
      LinearMap.sub_apply, Module.End.mul_apply, map_neg, smul_eq_mul, move]
    ring
  exact (LinearMap.mem_skewAdjointSubmodule _).mp (hsub X.property)

/-- A bilinear on the represented module evaluates the commutator in the
Clifford algebra itself. No covariance or bracket law is assumed. -/
theorem spinor_kks (hω : ω.IsAlt) (hε : ε ^ 2 = 1)
    (hγ : ∀ u x y, ω (π (ι Q u) x) y = ε * ω x (π (ι Q u) y))
    (ψ : S) (X Y : bivectors Q) :
    ω (π X.val ψ) (π Y.val ψ) =
      SouriauKKS.kksForm (moment ω (spinAction Q π) ψ) X Y :=
  pullback_kks hω (spinAction_skew Q π hε hγ) ψ X Y

end InfoGeometry.Clifford.BivectorMomentum
