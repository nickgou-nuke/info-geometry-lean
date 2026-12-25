/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
import InfoGeometry.OperatorAlgebra.EulerArnoldGrassmannCurvatureBridge
import InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction
import Mathlib.Algebra.Star.Basic
import Mathlib.Tactic.NoncommRing

/-!
# Trace, Plücker Mobility, and Brockett Double-Bracket Identification

On a real associative star algebra with a cyclic positive trace, this file constructs
the Plücker mobility induced by the trace pairing of commutators. It proves that, for
self-adjoint inputs, the Plücker cooling scalar and the trace pairing of the negative
Brockett double bracket are the same scalar.

The statement is finite algebraic. It does not assert an identification with a fluid
PDE, a nuclear Hamiltonian, or an infinite-dimensional Grassmannian.
-/

set_option autoImplicit false

namespace InfoGeometry.OperatorAlgebra.TracePluckerBrockettIdentification

open InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic
open InfoGeometry.OperatorAlgebra.EulerArnoldGrassmannCurvatureBridge
open InfoGeometry.OperatorAlgebra.NoncommGrassmannMetriplecticObstruction

section TraceInducedMobility

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- A `StarTrace` becomes a real-linear functional once its scalar homogeneity is supplied. -/
def starTraceLinearMap (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x) : A →ₗ[ℝ] ℝ where
  toFun := τ.toFun
  map_add' := τ.map_add'
  map_smul' := by
    intro r x
    exact hτsmul r x

omit [StarRing A] in
private theorem commBr_smul_left (r : ℝ) (x y : A) :
    commBr (r • x) y = r • commBr x y := by
  simp only [commBr, smul_mul_assoc, mul_smul_comm, ← smul_sub]

omit [StarRing A] in
private theorem commBr_smul_right (r : ℝ) (x y : A) :
    commBr x (r • y) = r • commBr x y := by
  simp only [commBr, smul_mul_assoc, mul_smul_comm, ← smul_sub]

/-- The commutator as a real-bilinear map. -/
private def commBilin : A →ₗ[ℝ] A →ₗ[ℝ] A :=
  LinearMap.mk₂ ℝ commBr
    (by
      intro x₁ x₂ y
      dsimp [commBr]
      noncomm_ring)
    (by
      intro r x y
      exact commBr_smul_left r x y)
    (by
      intro x y₁ y₂
      dsimp [commBr]
      noncomm_ring)
    (by
      intro r x y
      exact commBr_smul_right r x y)

/-- The real-linear trace pairing `(x,y) ↦ -τ(xy)`. -/
private def negTraceMulBilin (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x) :
    A →ₗ[ℝ] A →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -τ.toFun (x * y))
    (by
      intro x₁ x₂ y
      rw [add_mul, τ.map_add']
      ring)
    (by
      intro r x y
      rw [smul_mul_assoc, hτsmul]
      simp [smul_eq_mul])
    (by
      intro x y₁ y₂
      rw [mul_add, τ.map_add']
      ring)
    (by
      intro r x y
      rw [mul_smul_comm, hτsmul]
      simp [smul_eq_mul])

/-- A four-linear form induced by the trace of products of commutators:
`B₄(x,y;z,w) = -τ([x,y][z,w])`.

The extra scalar-linearity hypothesis is explicit because `StarTrace` only packages
additivity and cyclicity, not real homogeneity. -/
def traceCommutatorB4 (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x) :
    PluckerMobility4 ℝ A where
  B4 :=
    LinearMap.mk₂ ℝ
      (fun x y =>
        LinearMap.mk₂ ℝ
          (fun z w => negTraceMulBilin τ hτsmul (commBilin x y) (commBilin z w))
          (by
            intro z₁ z₂ w
            simp only [LinearMap.mk₂_apply, commBilin, negTraceMulBilin,
              LinearMap.map_add, LinearMap.add_apply])
          (by
            intro r z w
            simp only [LinearMap.mk₂_apply, commBilin, negTraceMulBilin,
              LinearMap.map_smul, LinearMap.smul_apply])
          (by
            intro z w₁ w₂
            simp only [LinearMap.mk₂_apply, commBilin, negTraceMulBilin,
              LinearMap.map_add])
          (by
            intro r z w
            simp only [LinearMap.mk₂_apply, commBilin, negTraceMulBilin,
              LinearMap.map_smul]))
      (by
        intro x₁ x₂ y
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, commBilin,
          negTraceMulBilin, LinearMap.map_add])
      (by
        intro r x y
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul,
          commBilin, negTraceMulBilin, LinearMap.map_smul])
      (by
        intro x y₁ y₂
        ext z w
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply, commBilin,
          negTraceMulBilin, LinearMap.map_add])
      (by
        intro r x y
        ext z w
        simp only [LinearMap.smul_apply, LinearMap.mk₂_apply, smul_eq_mul,
          commBilin, negTraceMulBilin, LinearMap.map_smul])
  alt_left x z w := by
    simp only [LinearMap.mk₂_apply, commBilin, commBr, sub_self, negTraceMulBilin,
      zero_mul]
    have hτzero : τ.toFun (0 : A) = 0 := by
      have h := τ.map_add' (0 : A) 0
      have hs : τ.toFun (0 : A) = τ.toFun (0 : A) + τ.toFun (0 : A) := by
        simpa using h
      linarith
    simp [hτzero]
  symm_pair x y z w := by
    simp only [LinearMap.mk₂_apply, commBilin, negTraceMulBilin]
    rw [τ.map_mul_comm']

@[simp] theorem traceCommutatorB4_apply (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x)
    (x y z w : A) :
    (traceCommutatorB4 τ hτsmul).B4 x y z w =
      -τ.toFun (commBr x y * commBr z w) := rfl

/-- For self-adjoint `x,y`, the diagonal value of the trace-induced mobility is the
nonnegative squared trace norm of their commutator. Positivity is stated on this
self-adjoint domain; no global PSD claim on all algebra elements is made. -/
theorem traceCommutatorB4_selfAdjoint_nonneg (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x)
    {x y : A} (hx : star x = x) (hy : star y = y) :
    0 ≤ (traceCommutatorB4 τ hτsmul).B4 x y x y := by
  have hbr : star (commBr x y) = -commBr x y := by
    dsimp [commBr]
    rw [star_sub, star_mul, star_mul, hx, hy]
    noncomm_ring
  rw [traceCommutatorB4_apply]
  have heq : -τ.toFun (commBr x y * commBr x y) =
      τ.toFun (star (commBr x y) * commBr x y) := by
    rw [hbr, neg_mul, τ.map_neg']
  rw [heq]
  exact τ.star_sq_nonneg (commBr x y)

end TraceInducedMobility

section CoolingIdentification

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A]

/-- Exact identification of two descriptions of dissipative energy production:
the trace pairing with the negative double commutator equals the trace-induced
Plücker metriplectic flow with driving gradient `-E` and wall `R`.

The reversible Lie–Poisson term vanishes here by antisymmetry (`dF = dH = E`). -/
theorem plucker_cooling_eq_trace_brockett
    (τ : StarTrace A)
    (hτsmul : ∀ (r : ℝ) (x : A), τ.toFun (r • x) = r * τ.toFun x)
    (φ : A →ₗ[ℝ] ℝ) (E R : A)
    (hE : star E = E) (hR : star R = R) :
    metriplectic2Flow φ (traceCommutatorB4 τ hτsmul) E E (-E) R =
      τ.toFun (E * (-commBr R (commBr R E))) := by
  have hbr : star (commBr R E) = -commBr R E := by
    dsimp [commBr]
    rw [star_sub, star_mul, star_mul, hR, hE]
    noncomm_ring
  have hmob : (traceCommutatorB4 τ hτsmul).B4 E R (-E) R =
      -normSq τ (commBr R E) := by
    rw [traceCommutatorB4_apply]
    have hcommER : commBr E R = -commBr R E := by
      dsimp [commBr]
      noncomm_ring
    have hcommNeg : commBr (-E) R = commBr R E := by
      dsimp [commBr]
      noncomm_ring
    rw [hcommER, hcommNeg]
    dsimp [normSq]
    rw [hbr, neg_mul, τ.map_neg']
  have hdouble :=
    tracial_double_comm_eq_inner (starTraceLinearMap τ hτsmul)
      (fun a b => τ.map_mul_comm' a b) hR E E
  have hdouble' : τ.toFun (E * commBr R (commBr R E)) =
      normSq τ (commBr R E) := by
    simpa [starTraceLinearMap, grassmannProj,
      NoncommGrassmannMetriplecticObstruction.comm, commBr, normSq, hE] using hdouble
  calc
    metriplectic2Flow φ (traceCommutatorB4 τ hτsmul) E E (-E) R
        = (traceCommutatorB4 τ hτsmul).B4 E R (-E) R := by
          rw [metriplectic2Flow, liePoisson_self, zero_add]
    _ = -normSq τ (commBr R E) := hmob
    _ = -τ.toFun (E * commBr R (commBr R E)) := by rw [hdouble']
    _ = τ.toFun (E * (-commBr R (commBr R E))) := by
          rw [mul_neg, τ.map_neg']

end CoolingIdentification

end InfoGeometry.OperatorAlgebra.TracePluckerBrockettIdentification
