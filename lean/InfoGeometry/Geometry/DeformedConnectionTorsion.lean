/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Mathlib.Tactic.Abel
set_option autoImplicit false

/-! # Torsion under a native affine-connection deformation

The carrier is Mathlib's covariant derivative on the actual tangent bundle. Adding
an endomorphism-valued one-form changes torsion by its alternating part. In the
native `addOneForm` convention, `A x v u` acts on the section value `v` in direction
`u`. Thus the change on `(u,v)` is `A x v u - A x u v`.

This distinguishes connection torsion from frame anholonomy without postulating
a custom Cartan-law structure or identifying a coefficient commutator with curvature.
-/

open scoped Manifold ContDiff

namespace InfoGeometry.Geometry.DeformedConnection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
  (A : ∀ x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] TangentSpace I x)

/-- Exact torsion variation for the native operation of adding a one-form. -/
theorem torsion_addOneForm_apply (x : M) (u v : TangentSpace I x) :
    (cov.addOneForm A).torsion x u v =
      cov.torsion x u v + A x v u - A x u v := by
  rw [(cov.addOneForm A).torsion_apply_eq_extend, cov.torsion_apply_eq_extend]
  simp only [CovariantDerivative.addOneForm, FiberBundle.extend_apply_self,
    add_apply]
  abel

/-- Pointwise torsion preservation is exactly symmetry of the added one-form. -/
theorem torsion_addOneForm_apply_eq_iff (x : M) (u v : TangentSpace I x) :
    (cov.addOneForm A).torsion x u v = cov.torsion x u v ↔ A x v u = A x u v := by
  rw [torsion_addOneForm_apply, sub_eq_iff_eq_add]
  exact add_left_cancel_iff

/-- The entire native torsion tensor is preserved exactly by symmetric perturbations. -/
theorem torsion_addOneForm_eq_iff :
    (cov.addOneForm A).torsion = cov.torsion ↔
      ∀ (x : M) (u v : TangentSpace I x), A x v u = A x u v := by
  constructor
  · intro h x u v
    apply (torsion_addOneForm_apply_eq_iff cov A x u v).1
    exact congrArg (fun T => T x u v) h
  · intro h
    funext x
    ext u v
    exact (torsion_addOneForm_apply_eq_iff cov A x u v).2 (h x u v)

/-- Starting with a torsion-free connection, symmetry is the exact torsion-free criterion. -/
theorem torsion_addOneForm_eq_zero_iff (hcov : cov.torsion = 0) :
    (cov.addOneForm A).torsion = 0 ↔
      ∀ (x : M) (u v : TangentSpace I x), A x v u = A x u v := by
  simpa only [hcov] using torsion_addOneForm_eq_iff cov A

end InfoGeometry.Geometry.DeformedConnection

#print axioms InfoGeometry.Geometry.DeformedConnection.torsion_addOneForm_apply
#print axioms InfoGeometry.Geometry.DeformedConnection.torsion_addOneForm_eq_iff
