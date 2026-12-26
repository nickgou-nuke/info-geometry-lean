/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SynthesisProjectorCurvature
import Mathlib.Basic.Real.Basic

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.CyclicEquivariantBerezinian
open Polynomial
open AlgebraicGeometry CategoryTheory
open InfoGeometry.Canonical.DrazinCyclicModule
open InfoGeometry.Canonical.SpectralJetScheme

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem synthesis_transport (U : A ≃ₐ[K] A) (W N : A) (p : Polynomial K) :
    synthesis (U W) (U N) p = U (synthesis W N p) := by
  simp only [synthesis_apply, aeval_algHom_apply, map_mul]

theorem annihilator_transport (U : A ≃ₐ[K] A) (W N : A) :
    annihilator (K := K) (U W) (U N) = annihilator (K := K) W N := by
  ext p
  simp only [mem_annihilator, synthesis_transport]
  constructor
  · intro h
    exact U.injective (h.trans (map_zero U).symm)
  · intro h
    rw [h, map_zero]

theorem exactOrder_transport (U : A ≃ₐ[K] A) (W N : A) (r : ℕ)
    (hr : ExactOrder W N r) : ExactOrder (U W) (U N) r := by
  constructor
  · rw [← map_pow, ← map_mul, hr.1, map_zero]
  · intro j hj h
    apply hr.2 j hj
    apply U.injective
    rw [map_mul, map_pow, map_zero]
    exact h

/-- Chiral reflection on polynomial coordinates, as opposed to a scalar
Pin phase on a frame lift. -/
theorem chiral_synthesis_reflect (U : A ≃ₐ[K] A) (W N : A) (p : Polynomial K)
    (hW : U W = W) (hN : U N = -N) :
    U (synthesis W N p) = synthesis W N (p.comp (-X)) := by
  rw [← synthesis_transport U W N p, hW, hN, synthesis_apply, synthesis_apply,
    aeval_comp, map_neg, aeval_X]

/-- Reflection of the actual nonreduced coordinate algebra. -/
def jetReflection (K : Type*) [Field K] (r : ℕ) :
    JetAlgebra K r →+* JetAlgebra K r :=
  Ideal.Quotient.lift (jetIdeal K r)
    ((Ideal.Quotient.mk (jetIdeal K r)).comp (aeval (-(X : Polynomial K))).toRingHom)
    (by
      intro p hp
      change p ∈ Ideal.span {(X ^ r : Polynomial K)} at hp
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
      change Ideal.Quotient.mk (jetIdeal K r) (aeval (-X) (X ^ r * q)) = 0
      simp only [map_mul, map_pow, aeval_X, map_neg]
      change (-jetCoordinate K r) ^ r * _ = 0
      rw [← neg_one_mul (jetCoordinate K r), mul_pow, coordinate_nilpotent, mul_zero, zero_mul])

theorem jetReflection_mk (r : ℕ) (p : Polynomial K) :
    jetReflection K r (Ideal.Quotient.mk (jetIdeal K r) p) =
      Ideal.Quotient.mk (jetIdeal K r) (p.comp (-X)) := by
  unfold jetReflection
  rw [Ideal.Quotient.lift_mk, comp_eq_aeval]
  rfl

theorem jetReflection_involutive (r : ℕ) :
    Function.Involutive (jetReflection K r) := by
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [jetReflection_mk, jetReflection_mk, comp_neg_X_comp_neg_X]

theorem jetReflection_coordinate (r : ℕ) :
    jetReflection K r (jetCoordinate K r) = -jetCoordinate K r := by
  unfold jetCoordinate
  rw [jetReflection_mk, X_comp, map_neg]

/-- Actual contravariant scheme morphism induced by chiral reflection. -/
def jetSchemeReflection (K : Type*) [Field K] (r : ℕ) :
    jetScheme K r ⟶ jetScheme K r :=
  Spec.map (CommRingCat.ofHom (jetReflection K r))

def evenRank (r : ℕ) := (r + 1) / 2
def oddRank (r : ℕ) := r / 2

theorem cyclic_grade_rank_sum (r : ℕ) : evenRank r + oddRank r = r := by
  unfold evenRank oddRank
  omega

theorem cyclic_index (r : ℕ) : evenRank r - oddRank r = r % 2 := by
  unfold evenRank oddRank
  omega

/-- The grading dimensions are counts of the alternating power basis
indices, not supplied ranks. -/
def evenIndicesEquiv (r : ℕ) : Fin (evenRank r) ≃ {j : Fin r // j.val % 2 = 0} where
  toFun i := ⟨⟨2 * i.val, by
    have h := i.isLt
    unfold evenRank at h
    omega⟩, by dsimp only; omega⟩
  invFun j := ⟨j.val.val / 2, by
    have hj := j.val.isLt
    unfold evenRank
    omega⟩
  left_inv i := by
    apply Fin.ext
    change 2 * i.val / 2 = i.val
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hj := j.property
    change 2 * (j.val.val / 2) = j.val.val
    omega

def oddIndicesEquiv (r : ℕ) : Fin (oddRank r) ≃ {j : Fin r // j.val % 2 = 1} where
  toFun i := ⟨⟨2 * i.val + 1, by
    have h := i.isLt
    unfold oddRank at h
    omega⟩, by dsimp only; omega⟩
  invFun j := ⟨j.val.val / 2, by
    have hj := j.val.isLt
    have hm := j.property
    unfold oddRank
    omega⟩
  left_inv i := by
    apply Fin.ext
    change (2 * i.val + 1) / 2 = i.val
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hm := j.property
    change 2 * (j.val.val / 2) + 1 = j.val.val
    omega

theorem even_indices_card (r : ℕ) :
    Fintype.card {j : Fin r // j.val % 2 = 0} = evenRank r := by
  simpa using Fintype.card_congr (evenIndicesEquiv r).symm

theorem odd_indices_card (r : ℕ) :
    Fintype.card {j : Fin r // j.val % 2 = 1} = oddRank r := by
  simpa using Fintype.card_congr (oddIndicesEquiv r).symm

theorem chiral_power_reflect (U : A ≃ₐ[K] A) (W N : A) (j : ℕ)
    (hW : U W = W) (hN : U N = -N) :
    U (W * N ^ j) = W * (-N) ^ j := by
  rw [map_mul, map_pow, hW, hN]

/-- Scalar multiplier on two graded finite frames. This is a determinant
ratio calculation, conditional on actual scalar projective lifts on
the two sectors, not on adjoint equivariance alone. -/
theorem berezinian_scalar_factor (r : ℕ) (z : ℝ)
    (E : Matrix (Fin (evenRank r)) (Fin (evenRank r)) ℝ)
    (O : Matrix (Fin (oddRank r)) (Fin (oddRank r)) ℝ) :
    (z • E).det / (z • O).det =
      (z ^ (evenRank r) / z ^ (oddRank r)) * (E.det / O.det) := by
  simp only [Matrix.det_smul, Fintype.card_fin]
  rw [div_mul_div_comm]

theorem pin_sign_length_factor (r : ℕ) (z : ℝ) (hz : z ^ 2 = 1) :
    z ^ (evenRank r) / z ^ (oddRank r) = z ^ r := by
  have hn : z ≠ 0 := by intro h; simp [h] at hz
  have hpow : z ^ (oddRank r) * z ^ (oddRank r) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, hz, one_pow]
  apply (div_eq_iff (pow_ne_zero _ hn)).2
  symm
  calc
    z ^ r * z ^ (oddRank r) = z ^ (evenRank r + oddRank r) * z ^ (oddRank r) := by
      rw [cyclic_grade_rank_sum]
    _ = z ^ (evenRank r) := by rw [pow_add, mul_assoc, hpow, mul_one]

end InfoGeometry.Canonical.CyclicEquivariantBerezinian
