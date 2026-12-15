/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceCurvatureTrace

/-!
# Normalization and orientation of the Peirce tangent trace form

The tangent equation and curvature trace retain their existing owners.
Here an additive cyclic functional gives the division-free identity
`τ ((2*p-1)*x*y) = τ (p*(x*y-y*x))`. It implies alternation in every
characteristic, not just where two is invertible. The doubled-commutator
formula records exactly where a later division by two would enter.

For tangent generators `x = [a,p]` and `y = [b,p]`, the form is
`-τ (p*[a,b])`. This fixes the KKS orientation convention explicitly.
No nondegeneracy, manifold, closed differential form, or analytic flow is
inferred from cyclicity. The matrix para-Hermitian construction must discharge
nondegeneracy separately.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm

open InfoGeometry.Core.PeirceTangent
open InfoGeometry.OperatorAlgebra.PeirceCurvatureTrace
open InfoGeometry.Clifford.ChiralProjectorBerryCurvature

variable {A M : Type*} [Ring A] [AddCommGroup M]

/-- Grading insertion equals the single-projector commutator trace.
Only the first argument's tangent equation is needed; no division occurs. -/
theorem cyclicFunctional_reflection_tangent_mul_eq
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p x : A} (hx : p * x + x * p = x) (y : A) :
    τ ((2 * p - 1) * x * y) = τ (p * (x * y - y * x)) := by
  have hr : (2 * p - 1) * x = p * x - x * p := by
    calc
      (2 * p - 1) * x =
          (p * x - x * p) + (p * x + x * p - x) := by noncomm_ring
      _ = p * x - x * p := by rw [hx]; simp
  rw [hr, sub_mul, map_sub, mul_sub, map_sub]
  have hc : τ (x * p * y) = τ (p * (y * x)) := by
    calc
      τ (x * p * y) = τ (x * (p * y)) := by rw [mul_assoc]
      _ = τ ((p * y) * x) := hτ _ _
      _ = τ (p * (y * x)) := by rw [mul_assoc]
  rw [hc, mul_assoc]

/-- The grading-inserted form is alternating even in characteristic two. -/
theorem cyclicFunctional_reflection_tangent_self_eq_zero
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p x : A} (hx : p * x + x * p = x) :
    τ ((2 * p - 1) * x * x) = 0 := by
  rw [cyclicFunctional_reflection_tangent_mul_eq τ hτ hx,
    sub_self, mul_zero, map_zero]

/-- Swapping two tangent arguments reverses the sign of the inserted trace. -/
theorem cyclicFunctional_reflection_tangent_skew
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p x y : A} (hx : p * x + x * p = x)
    (hy : p * y + y * p = y) :
    τ ((2 * p - 1) * y * x) = -τ ((2 * p - 1) * x * y) := by
  rw [cyclicFunctional_reflection_tangent_mul_eq τ hτ hy,
    cyclicFunctional_reflection_tangent_mul_eq τ hτ hx]
  have h : p * (y * x - x * y) = -(p * (x * y - y * x)) := by noncomm_ring
  rw [h, map_neg]

/-- The reflection-commutator trace is twice the form. This statement works
in any additive target; dividing by two requires an additional scalar context. -/
theorem cyclicFunctional_reflection_tangent_commutator
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p x y : A} (hx : p * x + x * p = x)
    (hy : p * y + y * p = y) :
    τ ((2 * p - 1) * (x * y - y * x)) =
      2 • τ ((2 * p - 1) * x * y) := by
  rw [mul_sub, ← mul_assoc, ← mul_assoc, map_sub,
    cyclicFunctional_reflection_tangent_skew τ hτ hx hy, sub_neg_eq_add, two_nsmul]

/-- The algebraic form agrees with the existing sandwiched projector curvature
trace. This is a pointwise identity, not a closedness theorem for a manifold. -/
theorem cyclicFunctional_reflection_eq_curvature_trace
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p x : A} (hp : p * p = p) (hx : p * x + x * p = x) (y : A) :
    τ ((2 * p - 1) * x * y) = τ (projectorCurvature p x y) := by
  rw [trace_projectorCurvature τ hτ hp]
  exact cyclicFunctional_reflection_tangent_mul_eq τ hτ hx y

/-- With infinitesimal-conjugation convention `x=[a,p]`, the inserted trace
has the negative KKS orientation relative to `+τ(p*[a,b])`. -/
theorem cyclicFunctional_tangent_form_kks
    (τ : A →+ M) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {p : A} (hp : p * p = p) (a b : A) :
    τ ((2 * p - 1) * (a * p - p * a) * (b * p - p * b)) =
      -τ (p * (a * b - b * a)) := by
  rw [cyclicFunctional_reflection_eq_curvature_trace τ hτ hp (commutator_tangent hp a)]
  change τ (projectorCurvature p (a * p - p * a) (commutator b p)) = _
  rw [trace_projectorCurvature_gauge τ hτ hp (commutator_tangent hp a) b]
  rw [mul_sub, map_sub, mul_sub, map_sub]
  have hleft : τ (b * (a * p)) = τ (p * (b * a)) := by
    calc
      τ (b * (a * p)) = τ ((b * a) * p) := by rw [mul_assoc]
      _ = τ (p * (b * a)) := hτ _ _
  have hright : τ (b * (p * a)) = τ (p * (a * b)) := by
    calc
      τ (b * (p * a)) = τ ((p * a) * b) := hτ _ _
      _ = τ (p * (a * b)) := by rw [mul_assoc]
  rw [hleft, hright]
  abel

end InfoGeometry.OperatorAlgebra.PeirceTangentTraceForm
