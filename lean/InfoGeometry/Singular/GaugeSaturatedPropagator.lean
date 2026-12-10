/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Singular.MoorePenrose
import Mathlib.LinearAlgebra.BilinearForm.Basic
set_option autoImplicit false

/-!
# Source saturation for a gauge-degenerate kinetic operator

The first Penrose equation `A * G * A = A` is enough to make an inverse
independent of its choice after both sources factor through a self-adjoint
operator `A`. This statement retains the order of every product in an
arbitrary star ring. Under a change of variables, the kinetic operator and
the sources transform by congruence, while the inner inverse transforms
contragrediently; no covariance of a fixed-metric Moore--Penrose choice is
asserted.

On a real Hilbert space, a self-adjoint operator with closed range satisfies
`range A = (ker A)ᗮ`. A complete gauge generator `N`, with
`range N = ker A`, therefore identifies the source constraint `N.adjoint j = 0`
with membership in `range A`. The existing, constructed Moore--Penrose inverse
then supplies a solution and a canonical saturated bilinear form. No inverse
existence or source-independence conclusion is stored in a new structure.

These are statements at a fixed parameter value. In a kinetic family, the
completeness hypothesis must be established at that value, usually off shell.
At a physical pole the kinetic kernel may enlarge beyond the gauge range.
The theorems do not identify those extra null modes as gauge modes, or replace
the off-shell propagator by the pointwise Moore--Penrose inverse at the pole.
No Laurent expansion, residue positivity, or particle-count theorem is claimed.
The source obligations are Kummitus, arXiv:2603.22451v1, equations (6)--(8),
page 3; the Hilbert-space specialization here uses real bounded operators.
-/

namespace InfoGeometry.Singular.GaugeSaturatedPropagator

section StarRing

variable {R : Type*} [Ring R] [StarRing R]

/-- Saturating an inner inverse with two sources in the image removes the
choice of inverse, without commuting any operator factors. -/
theorem source_sandwich (A G : R) (hA : star A = A)
    (hG : A * G * A = A) (x y : R) :
    star (A * x) * G * (A * y) = star x * A * y := by
  rw [star_mul, hA]
  calc
    star x * A * G * (A * y) = star x * (A * G * A) * y := by
      simp only [mul_assoc]
    _ = star x * A * y := by rw [hG]

/-- Two inner inverses have identical saturated pairings on image sources. -/
theorem source_sandwich_independent (A G H : R) (hA : star A = A)
    (hG : A * G * A = A) (hH : A * H * A = A) (x y : R) :
    star (A * x) * G * (A * y) = star (A * x) * H * (A * y) := by
  rw [source_sandwich A G hA hG, source_sandwich A H hA hH]

/-- An arbitrary invertible change of variables transports the inner-inverse
equation by congruence. This need not transport the fixed-metric Penrose choice. -/
theorem inner_inverse_congruence (A G : R) (hG : A * G * A = A) (u : Rˣ) :
    (star (u : R) * A * (u : R)) *
        ((↑u⁻¹ : R) * G * star (↑u⁻¹ : R)) *
        (star (u : R) * A * (u : R)) =
      star (u : R) * A * (u : R) := by
  have hstar (z : R) :
      star (↑u⁻¹ : R) * (star (u : R) * z) = z := by
    rw [← mul_assoc, ← star_mul]
    simp
  calc
    (star (u : R) * A * (u : R)) *
          ((↑u⁻¹ : R) * G * star (↑u⁻¹ : R)) *
          (star (u : R) * A * (u : R)) =
        star (u : R) * (A * G * A) * (u : R) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left, hstar]
    _ = star (u : R) * A * (u : R) := by rw [hG]

/-- Sources transform by the adjoint of the variable change. The resulting
pairing is invariant for the contragrediently transported inverse. -/
theorem saturated_pairing_congruence (G j k : R) (u : Rˣ) :
    star (star (u : R) * j) *
        ((↑u⁻¹ : R) * G * star (↑u⁻¹ : R)) * (star (u : R) * k) =
      star j * G * k := by
  have hstar (z : R) :
      star (↑u⁻¹ : R) * (star (u : R) * z) = z := by
    rw [← mul_assoc, ← star_mul]
    simp
  simp only [star_mul, star_star, mul_assoc, Units.mul_inv_cancel_left, hstar]

end StarRing

section RealHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The native real bilinear form obtained by saturating an operator between
two source vectors. -/
noncomputable def saturatedBilinForm (G : E →L[ℝ] E) :
    LinearMap.BilinForm ℝ E :=
  (innerₗ E).compl₂ G.toLinearMap

@[simp] theorem saturatedBilinForm_apply (G : E →L[ℝ] E) (j k : E) :
    saturatedBilinForm G j k = inner ℝ j (G k) := rfl

variable [CompleteSpace E]

/-- The Hilbert-space saturation identity uses only self-adjointness and the
first inner-inverse equation; positivity of the kinetic operator is not needed. -/
theorem saturatedBilinForm_image (A G : E →L[ℝ] E)
    (hA : A.adjoint = A) (hG : (A.comp G).comp A = A) (x y : E) :
    saturatedBilinForm G (A x) (A y) = inner ℝ x (A y) := by
  have h_apply := congrArg (fun T : E →L[ℝ] E => T y) hG
  change A (G (A y)) = A y at h_apply
  change inner ℝ (A x) (G (A y)) = inner ℝ x (A y)
  calc
    inner ℝ (A x) (G (A y)) = inner ℝ x (A.adjoint (G (A y))) :=
      (ContinuousLinearMap.adjoint_inner_right A x (G (A y))).symm
    _ = inner ℝ x (A y) := by rw [hA, h_apply]

/-- Saturated forms agree on the actual range of a self-adjoint operator,
regardless of the choice of its inner inverse. -/
theorem saturatedBilinForm_eq_on_range (A G H : E →L[ℝ] E)
    (hA : A.adjoint = A) (hG : (A.comp G).comp A = A)
    (hH : (A.comp H).comp A = A) {j k : E}
    (hj : j ∈ A.range) (hk : k ∈ A.range) :
    saturatedBilinForm G j k = saturatedBilinForm H j k := by
  obtain ⟨x, rfl⟩ := hj
  obtain ⟨y, rfl⟩ := hk
  exact (saturatedBilinForm_image A G hA hG x y).trans
    (saturatedBilinForm_image A H hA hH x y).symm

/-- Closed range is the hypothesis removing the closure in the Hilbert-space
range/kernel duality theorem. -/
theorem range_eq_orthogonal_ker (A : E →L[ℝ] E)
    (hA : A.adjoint = A) (hClosedRange : IsClosed (A.range : Set E)) :
    A.range = (A.ker)ᗮ := by
  simpa only [hA, hClosedRange.submodule_topologicalClosure_eq] using
    A.orthogonal_ker.symm

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F]

/-- A complete gauge generator converts its adjoint source constraint into
membership in the kinetic range. Completeness is equality of native submodules,
not an assumed source-independence law. -/
theorem gauge_constraint_iff_mem_range (A : E →L[ℝ] E)
    (hA : A.adjoint = A) (hClosedRange : IsClosed (A.range : Set E))
    (N : F →L[ℝ] E) (hN : N.range = A.ker) (j : E) :
    N.adjoint j = 0 ↔ j ∈ A.range := by
  change j ∈ N.adjoint.ker ↔ j ∈ A.range
  rw [← N.orthogonal_range, hN, ← range_eq_orthogonal_ker A hA hClosedRange]

/-- The previously constructed Moore--Penrose operator solves the kinetic
equation on every source in the actual range. -/
theorem moorePenroseInverse_solves_of_mem_range (A : E →L[ℝ] E)
    (hClosedRange : IsClosed (A.range : Set E)) {j : E} (hj : j ∈ A.range) :
    A (MoorePenrose.moorePenroseInverse A hClosedRange j) = j := by
  obtain ⟨x, rfl⟩ := hj
  exact congrArg (fun T : E →L[ℝ] E => T x)
    (MoorePenrose.isMoorePenroseInverse_moorePenroseInverse A hClosedRange).1

/-- Canonical saturation uses the constructed inverse from the existing
Moore--Penrose owner. Its first Penrose equation is proved there. -/
theorem saturatedBilinForm_moorePenrose_image (A : E →L[ℝ] E)
    (hA : A.adjoint = A) (hClosedRange : IsClosed (A.range : Set E)) (x y : E) :
    saturatedBilinForm (MoorePenrose.moorePenroseInverse A hClosedRange)
        (A x) (A y) = inner ℝ x (A y) :=
  saturatedBilinForm_image A _ hA
    (MoorePenrose.isMoorePenroseInverse_moorePenroseInverse A hClosedRange).1 x y

/-- The restriction to the native admissible-source submodule is a canonical
bilinear form: every inner inverse gives the same form as the constructed one. -/
theorem saturatedBilinForm_restrict_eq_moorePenrose (A G : E →L[ℝ] E)
    (hA : A.adjoint = A) (hClosedRange : IsClosed (A.range : Set E))
    (hG : (A.comp G).comp A = A) :
    (saturatedBilinForm G).restrict A.range =
      (saturatedBilinForm (MoorePenrose.moorePenroseInverse A hClosedRange)).restrict
        A.range := by
  apply LinearMap.ext
  intro j
  apply LinearMap.ext
  intro k
  exact saturatedBilinForm_eq_on_range A G _ hA hG
    (MoorePenrose.isMoorePenroseInverse_moorePenroseInverse A hClosedRange).1
    j.property k.property

/-- The complete gauge-source constraints imply canonical saturation. This
fixed-parameter theorem requires `range N = ker A` at the parameter being used. -/
theorem saturatedBilinForm_eq_moorePenrose_of_gauge_constraints
    (A G : E →L[ℝ] E) (hA : A.adjoint = A)
    (hClosedRange : IsClosed (A.range : Set E)) (hG : (A.comp G).comp A = A)
    (N : F →L[ℝ] E) (hN : N.range = A.ker) (j k : E)
    (hj : N.adjoint j = 0) (hk : N.adjoint k = 0) :
    saturatedBilinForm G j k =
      saturatedBilinForm (MoorePenrose.moorePenroseInverse A hClosedRange) j k := by
  exact saturatedBilinForm_eq_on_range A G _ hA hG
    (MoorePenrose.isMoorePenroseInverse_moorePenroseInverse A hClosedRange).1
    ((gauge_constraint_iff_mem_range A hA hClosedRange N hN j).mp hj)
    ((gauge_constraint_iff_mem_range A hA hClosedRange N hN k).mp hk)

end RealHilbert

end InfoGeometry.Singular.GaugeSaturatedPropagator
