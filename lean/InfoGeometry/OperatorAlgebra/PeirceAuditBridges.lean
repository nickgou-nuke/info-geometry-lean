/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import InfoGeometry.Core.TripotentEigenspaces
import InfoGeometry.Physics.Algebra.TripotentFiveGradingDecomposition
import InfoGeometry.OperatorAlgebra.PeirceSpine.GradedTraceMoments
import InfoGeometry.Physics.NoncommutativeZornBdGDerivations
set_option autoImplicit false

/-!
# Peirce Audit Bridges

The intake resolves into four different outcomes:

1. The generic involutive-automorphism superderivation identities and centrality
   biconditional are proved below. Its concrete matrix witness is only a
   nonzero commutator, not a superderivation representation.
2. The Peirce power commutator and cyclic trace vanishing are already owned by
   `InfoGeometry.OperatorAlgebra.PeirceSpine.GradedTraceMoments`:
   `grading_metric_power_eq_commutator` and `cyclic_grading_metric_power_zero`.
   Those declarations use the same idempotent and cone definitions as the
   intake, so this module does not duplicate their proof/API.
3. The tripotent projectors, direct five-range decomposition, adjoint
   eigenspace correspondence, and eigenspace product law are owned by
   `InfoGeometry.Physics.Algebra` and `InfoGeometry.Core.TripotentEigenspaces`.
   The declarations below connect the intake's explicit polynomial pieces to
   those projectors and prove the involution collapse from the owned projectors.
4. The noncommutative Zorn cross product is reused from
   `InfoGeometry.Physics.NoncommutativeZornBdGDerivations`; this module proves a
   concrete matrix-coefficient self-cross component is nonzero. It does not
   identify that component with a separate `Σ₊(U)^2` expression.

The dyad contraction law is already owned by
`InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder_fierz_product`;
`InfoGeometry.CliffordWeyl.DiracBilinearChannels.diracDyad_minor_eq_zero` covers
the Dirac `Fin 4` dyad. This module adds the arbitrary-finite-dimension metric
dyad minor identity. The stronger Weyl-carrier spin-current total
antisymmetry/Hodge-dual claim remains open: the existing
`InfoGeometry.Canonical.TorsionSpinorGammaBridge` has a distinct `Fin 4`
Dirac–Pauli carrier and uses `Σ = (i / 4)[γ, γ]`, a factor of two from the
intake's `(i / 8)` convention. No comparison map or normalization theorem is
claimed here.
-/

noncomputable section

namespace PeirceAuditBridges

open Matrix
open scoped Matrix
open InfoGeometry.Physics.Algebra

/-! ## Part 1: Superderivation identities and a matrix commutator witness -/

section Superderivations

variable {R : Type*} [Ring R]

/-- Intrinsic graded superderivation `δ_Q(X) = Q X - θ(X) Q` for an involutive automorphism `θ`. -/
def superDeriv (θ : R ≃+* R) (Q X : R) : R := Q * X - θ X * Q

theorem superDeriv_sq_eq_ad (θ : R ≃+* R) (hθ2 : ∀ x, θ (θ x) = x)
    (Q : R) (hQ_odd : θ Q = -Q) (X : R) :
    superDeriv θ Q (superDeriv θ Q X) = (Q * Q) * X - X * (Q * Q) := by
  unfold superDeriv
  rw [map_sub, map_mul, map_mul, hQ_odd, hθ2 X]
  noncomm_ring

theorem superDeriv_anticomm_eq_ad (θ : R ≃+* R) (hθ2 : ∀ x, θ (θ x) = x)
    (Q T : R) (hQ_odd : θ Q = -Q) (hT_odd : θ T = -T) (X : R) :
    superDeriv θ Q (superDeriv θ T X) + superDeriv θ T (superDeriv θ Q X) =
      (Q * T + T * Q) * X - X * (Q * T + T * Q) := by
  unfold superDeriv
  rw [map_sub, map_mul, map_mul, hT_odd, hθ2 X, map_sub, map_mul, map_mul, hQ_odd, hθ2 X]
  noncomm_ring

/-- **Exact Centrality Biconditional:** `δ_Q² = 0 ↔ Q² ∈ Center(R)`.
Nilpotence `Q² = 0` is sufficient, NOT necessary. -/
theorem superDeriv_sq_zero_iff_central (θ : R ≃+* R) (hθ2 : ∀ x, θ (θ x) = x)
    (Q : R) (hQ_odd : θ Q = -Q) :
    (∀ X : R, superDeriv θ Q (superDeriv θ Q X) = 0) ↔ ∀ X : R, (Q * Q) * X = X * (Q * Q) := by
  constructor
  · intro h X
    have hX := h X
    rw [superDeriv_sq_eq_ad θ hθ2 Q hQ_odd X] at hX
    exact sub_eq_zero.mp hX
  · intro h X
    rw [superDeriv_sq_eq_ad θ hθ2 Q hQ_odd X, h X, sub_self]

/-- **CAR Scalar Contraction Vanishing (§3):**
Whenever `{Q, T} = 1` (single normalized CAR pair), `{δ_Q, δ_T} = ad_1 = 0` identically. -/
theorem normalized_CAR_superderiv_vanishes (θ : R ≃+* R) (hθ2 : ∀ x, θ (θ x) = x)
    (Q T : R) (hQ_odd : θ Q = -Q) (hT_odd : θ T = -T) (hCAR : Q * T + T * Q = 1) (X : R) :
    superDeriv θ Q (superDeriv θ T X) + superDeriv θ T (superDeriv θ Q X) = 0 := by
  rw [superDeriv_anticomm_eq_ad θ hθ2 Q T hQ_odd hT_odd X, hCAR, one_mul, mul_one, sub_self]

/-- A concrete nonzero commutator in `M₃(ℝ)`; this does not assert a superderivation
representation for the chosen matrices. -/
theorem noncentral_matrix_commutator_witness :
    let V : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
    let X : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 0, 0, 0]
    V * X - X * V ≠ 0 := by
  intro V X h
  have h02 := congrFun (congrFun h 0) 2
  simp [V, X] at h02

end Superderivations

/-! ## Part 2: Reuse the Peirce trace identity and witness noncommutative Zorn self-cross -/

/-! The exact theorems are imported from
`InfoGeometry.OperatorAlgebra.PeirceSpine.GradedTraceMoments`; see
`grading_metric_power_eq_commutator` and `cyclic_grading_metric_power_zero`.
-/

/-- A concrete nonzero component of the repository's noncommutative Zorn
self-cross product over matrix coefficients. This proves the component
commutator witness, without asserting a separate `Σ₊(U)^2` identity. -/
theorem operator_zorn_self_cross_ne_zero :
    let U : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
      ![!![1, 0; 0, 0], !![0, 1; 0, 0], 0]
    InfoGeometry.Physics.NoncommutativeZornBdGDerivations.crossNC U U 2 ≠ 0 := by
  intro U h
  have hformula :=
    InfoGeometry.Physics.NoncommutativeZornBdGDerivations.crossNC_self_commutators U
  rw [hformula.2.2] at h
  have h01 := congrFun (congrFun h 0) 1
  simp [U] at h01

/-! ## Part 3: Tripotent projector bridge -/

section Tripotent5Grading

variable {R : Type*} [Ring R] [Algebra ℝ R]

theorem explicit_grade_projector_formulas (e x : R) :
    fiveGradeProjector e .negTwo x = projNeg e * x * projPos e ∧
    fiveGradeProjector e .negOne x =
      projZero e * x * projPos e + projNeg e * x * projZero e ∧
    fiveGradeProjector e .zero x =
      projPos e * x * projPos e + projZero e * x * projZero e + projNeg e * x * projNeg e ∧
    fiveGradeProjector e .posOne x =
      projPos e * x * projZero e + projZero e * x * projNeg e ∧
    fiveGradeProjector e .posTwo x = projPos e * x * projNeg e := by
  simp [fiveGradeProjector, gradeNegTwoProjector, gradeNegOneProjector,
    gradeZeroProjector, gradePosOneProjector, gradePosTwoProjector,
    jointPeirceProjector, peirceLeft, peirceRight, peirceProjector, mul_assoc]

theorem involution_kills_odd (e x : R) (he : e * e = 1) :
    gradePosOneProjector e x = 0 ∧ gradeNegOneProjector e x = 0 := by
  have hz : projZero e = 0 := by simp [projZero, he]
  constructor <;>
    simp [gradePosOneProjector, gradeNegOneProjector, jointPeirceProjector,
      peirceLeft, peirceRight, peirceProjector, hz]

theorem explicit_grade_components_recompose (e x : R) :
    projNeg e * x * projPos e +
      (projZero e * x * projPos e + projNeg e * x * projZero e) +
      (projPos e * x * projPos e + projZero e * x * projZero e + projNeg e * x * projNeg e) +
      (projPos e * x * projZero e + projZero e * x * projNeg e) +
      projPos e * x * projNeg e = x := by
  have h := fiveGrade_recompose_decompose e x
  simpa [fiveGradeRecomposeLinear, fiveGradeDecomposeLinear,
    fiveGradeComponentLinear, fiveGradeProjector,
    gradeNegTwoProjector, gradeNegOneProjector, gradeZeroProjector,
    gradePosOneProjector, gradePosTwoProjector,
    jointPeirceProjector, peirceLeft, peirceRight, peirceProjector, mul_assoc] using h

end Tripotent5Grading

/-! ## Part 4: Arbitrary-finite-dimension metric dyad minors -/

/-- Every two-by-two minor of a metric-twisted spinor dyad vanishes. The row
factor may be arbitrary; the metric changes that row but not the rank-one form. -/
theorem metric_dyad_minor_vanishes {n : ℕ}
    (η : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ)
    (i₁ i₂ j₁ j₂ : Fin n) :
    let D := Matrix.vecMulVec u (Matrix.vecMul (star v) η)
    D i₁ j₁ * D i₂ j₂ - D i₁ j₂ * D i₂ j₁ = 0 := by
  simp only [Matrix.vecMulVec_apply]
  exact sub_eq_zero.mpr (by ac_rfl)

end PeirceAuditBridges

end
