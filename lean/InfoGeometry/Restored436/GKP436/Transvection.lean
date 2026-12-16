/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Alternating-form transvections from square-zero endomorphisms

For a native alternating bilinear form `B`, the rank-at-most-one operator
`N B u` sends `x` to `B u x • u`. Its square is zero. The associated shear
is mathlib's native `LinearEquiv.transvection`, with linear maps `1 + N`
and `1 - N` in the two directions.

These are the algebraic symplectic shears of Conrad, Burchards and Flammia,
arXiv:2407.03270v3, Section II, equations (12)--(14). No nondegeneracy,
finite-dimensionality, characteristic restriction, or topology is needed.
The statements concern linear maps and their ordered compositions. They
do not construct a mapping class group, quantum gate, or lattice moduli space.

The construction reuses `Mathlib.LinearAlgebra.Transvection.Basic`.
Related repository specializations include the characteristic-two shears
in `InfoGeometry.Quantum.ThreeQubitPauliHexagonShear`.
-/

set_option autoImplicit false

namespace InfoGeometry.Arithmetic.GKPTransvection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The native rank-at-most-one endomorphism obtained by contracting the first slot. -/
def N (B : LinearMap.BilinForm R M) (u : M) : Module.End R M :=
  (B u).smulRight u

@[simp] theorem N_apply (B : LinearMap.BilinForm R M) (u x : M) :
    N B u x = B u x • u := rfl

/-- Ordered composition retains the pairing between the two directions. -/
theorem N_mul_apply (B : LinearMap.BilinForm R M) (u v x : M) :
    (N B u * N B v) x = (B v x * B u v) • u := by
  change B u (B v x • v) • u = (B v x * B u v) • u
  rw [LinearMap.BilinForm.smul_right]

theorem N_mul_eq_zero (B : LinearMap.BilinForm R M) (u v : M)
    (huv : B u v = 0) : N B u * N B v = 0 := by
  ext x
  change (N B u * N B v) x = 0
  rw [N_mul_apply, huv, mul_zero, zero_smul]

/-- Alternation makes the contracted endomorphism square-zero. -/
theorem N_sq (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (u : M) :
    N B u ^ 2 = 0 := by
  rw [pow_two]
  exact N_mul_eq_zero B u u (hB.self_eq_zero u)

/-- The shear is the existing native transvection of a functional and a vector. -/
def transvection (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (u : M) :
    M ≃ₗ[R] M :=
  LinearEquiv.transvection (f := B u) (v := u) (hB.self_eq_zero u)

@[simp] theorem transvection_apply (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u x : M) : transvection B hB u x = x + B u x • u := rfl

@[simp] theorem transvection_symm_apply (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u x : M) : (transvection B hB u).symm x = x - B u x • u := by
  change x + B u x • (-u) = x - B u x • u
  simp only [smul_neg, sub_eq_add_neg]

theorem transvection_toLinearMap (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u : M) : (transvection B hB u : Module.End R M) = 1 + N B u := by
  ext x
  rfl

theorem transvection_symm_toLinearMap (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u : M) : ((transvection B hB u).symm : Module.End R M) = 1 - N B u := by
  ext x
  exact transvection_symm_apply B hB u x

/-- The entire bilinear form, including its nonzero values, is preserved. -/
theorem preserves (B : LinearMap.BilinForm R M) (hB : B.IsAlt) (u x y : M) :
    B (transvection B hB u x) (transvection B hB u y) = B x y := by
  have hscalar : (B (transvection B hB u x) (transvection B hB u y) : R) = B x y := by
    simp only [transvection_apply, LinearMap.BilinForm.add_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hB.self_eq_zero u]
    rw [← hB.neg_eq u x]
    ring
  exact hscalar

theorem fixes_orthogonal (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u x : M) (hux : B u x = 0) : transvection B hB u x = x := by
  simp [hux]

/-- Conjugation of the square-zero operator transports its direction. -/
theorem N_covariance (B : LinearMap.BilinForm R M) (f : M ≃ₗ[R] M)
    (hf : ∀ x y, B (f x) (f y) = B x y) (u : M) :
    (f : Module.End R M) * N B u * (f.symm : Module.End R M) = N B (f u) := by
  have hcov (x : M) : B (f u) x = B u (f.symm x) := by
    simpa only [LinearEquiv.apply_symm_apply] using hf u (f.symm x)
  ext x
  change f (B u (f.symm x) • u) = B (f u) x • f u
  rw [map_smul, hcov x]

/-- The actual native linear equivalences satisfy the conjugation law. -/
theorem covariance (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (f : M ≃ₗ[R] M) (hf : ∀ x y, B (f x) (f y) = B x y) (u : M) :
    f * transvection B hB u * f.symm = transvection B hB (f u) := by
  have hcov (x : M) : B (f u) x = B u (f.symm x) := by
    simpa only [LinearEquiv.apply_symm_apply] using hf u (f.symm x)
  ext x
  change f (transvection B hB u (f.symm x)) = transvection B hB (f u) x
  simp only [transvection_apply, map_add, map_smul,
    LinearEquiv.apply_symm_apply, hcov x]

theorem transvection_conjugate (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u v : M) :
    transvection B hB u * transvection B hB v * (transvection B hB u).symm =
      transvection B hB (transvection B hB u v) :=
  covariance B hB (transvection B hB u) (preserves B hB u) v

/-- Orthogonal directions have commuting shear operators. -/
theorem commute_of_orthogonal (B : LinearMap.BilinForm R M) (hB : B.IsAlt)
    (u v : M) (huv : B u v = 0) :
    Commute (transvection B hB u) (transvection B hB v) := by
  have hvu : B v u = 0 := by rw [← hB.neg_eq u v, huv, neg_zero]
  change transvection B hB u * transvection B hB v =
    transvection B hB v * transvection B hB u
  ext x
  change transvection B hB u (transvection B hB v x) =
    transvection B hB v (transvection B hB u x)
  simp only [transvection_apply, LinearMap.BilinForm.add_right,
    LinearMap.BilinForm.smul_right, huv, hvu, mul_zero, add_zero]
  exact add_right_comm x _ _

section Plane

/-- The standard alternating form on the coordinate plane. -/
def planeForm : LinearMap.BilinForm R (R × R) where
  toFun u :=
    { toFun := fun v => u.1 * v.2 - u.2 * v.1
      map_add' := by
        intro v w
        change (u.1 * (v.2 + w.2) - u.2 * (v.1 + w.1) : R) =
          (u.1 * v.2 - u.2 * v.1) + (u.1 * w.2 - u.2 * w.1)
        rw [mul_add, mul_add, add_sub_add_comm]
      map_smul' := by
        intro c v
        change (u.1 * (c * v.2) - u.2 * (c * v.1) : R) =
          c * (u.1 * v.2 - u.2 * v.1)
        rw [mul_left_comm u.1 c v.2, mul_left_comm u.2 c v.1, mul_sub] }
  map_add' := by
    intro u v
    apply LinearMap.ext
    intro w
    change (u.1 + v.1) * w.2 - (u.2 + v.2) * w.1 =
      (u.1 * w.2 - u.2 * w.1) + (v.1 * w.2 - v.2 * w.1)
    ring
  map_smul' := by
    intro c u
    apply LinearMap.ext
    intro v
    change (c * u.1) * v.2 - (c * u.2) * v.1 =
      c * (u.1 * v.2 - u.2 * v.1)
    ring

@[simp] theorem planeForm_apply (u v : R × R) :
    planeForm u v = u.1 * v.2 - u.2 * v.1 := rfl

theorem planeForm_isAlt : (planeForm (R := R)).IsAlt := by
  intro u
  change u.1 * u.2 - u.2 * u.1 = 0
  ring

/-- The construction retains noncommutativity on the standard plane. -/
theorem plane_noncommute [Nontrivial R] :
    ¬ Commute (transvection (planeForm (R := R)) planeForm_isAlt (1, 0))
      (transvection (planeForm (R := R)) planeForm_isAlt (0, 1)) := by
  intro h
  have he := congrArg (fun e : (R × R) ≃ₗ[R] (R × R) => (e (1, 0)).1) h.eq
  simp [mul_apply_eq_comp, transvection_apply, planeForm] at he

end Plane

end InfoGeometry.Arithmetic.GKPTransvection
