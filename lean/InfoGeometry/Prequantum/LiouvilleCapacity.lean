/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Ring

/-!
# InfoGeometry.Prequantum.LiouvilleCapacity

The theorem-safe core here is purely algebraic:

* the infinitesimal Liouville identity for every quadratic Hamiltonian on
  two-dimensional phase space;
* the exact determinant criterion for preservation of symplectic area;
* the exact zero set of a scalar metric flux.

This does **not** formalize Gromov non-squeezing as a theorem.
-/

set_option autoImplicit false

namespace InfoGeometry.Prequantum.LiouvilleCapacity

/-- Souriau-style grandcanonical potential. -/
def S_potential {A : Type*} [Ring A] [Algebra ℝ A]
    (H N : A) (β μ : ℝ) : A :=
  - (algebraMap ℝ A β) * (H - (algebraMap ℝ A μ) * N)

/-- The scalar metric flux vanishes exactly when at least one of its three
factors vanishes. This records the full zero set, not just the vacuum case. -/
theorem metric_flux_zero_iff {A : Type*}
    (metric : A → A → ℝ) (X N : A) (β dμ : ℝ) :
    dμ * (β * metric X N) = 0 ↔ dμ = 0 ∨ β = 0 ∨ metric X N = 0 := by
  simp only [mul_eq_zero]

/-- 2D phase-space vectors. -/
structure Vector2D where
  x1 : ℝ
  x2 : ℝ

/-- 2D real linear maps. -/
structure Matrix2D where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

instance : Inhabited Matrix2D := ⟨⟨1, 0, 0, 1⟩⟩

/-- The 2D symplectic area form. -/
def omega (x y : Vector2D) : ℝ :=
  x.x1 * y.x2 - x.x2 * y.x1

/-- The determinant of a `2 × 2` real matrix. -/
def det_2d (L : Matrix2D) : ℝ :=
  L.a * L.d - L.b * L.c

/-- Matrix action on 2D phase-space vectors. -/
def apply (L : Matrix2D) (v : Vector2D) : Vector2D :=
  ⟨L.a * v.x1 + L.b * v.x2, L.c * v.x1 + L.d * v.x2⟩

/-- Linear Hamiltonian vector field associated with
`H(q,p) = (a q² + 2 b q p + c p²) / 2`, in canonical coordinates. -/
def quadraticHamiltonianVectorField (a b c : ℝ) (v : Vector2D) : Vector2D :=
  ⟨b * v.x1 + c * v.x2, -(a * v.x1 + b * v.x2)⟩

/-- The Hamiltonian linearization is infinitesimally symplectic: the two terms
are the derivative of the area pairing when both arguments evolve by this
Hamiltonian vector field. This is the two-dimensional Liouville identity. -/
theorem quadraticHamiltonianVectorField_infinitesimally_preserves_omega
    (a b c : ℝ) (x y : Vector2D) :
    omega (quadraticHamiltonianVectorField a b c x) y +
      omega x (quadraticHamiltonianVectorField a b c y) = 0 := by
  simp [omega, quadraticHamiltonianVectorField]
  ring

/-- Position shear parameterized by `t`, associated with the quadratic potential. -/
def quadraticPositionShear (a t : ℝ) (v : Vector2D) : Vector2D :=
  ⟨v.x1, v.x2 - (a * t) * v.x1⟩

/-- Momentum shear parameterized by `t`, associated with the quadratic kinetic energy. -/
def quadraticMomentumShear (c t : ℝ) (v : Vector2D) : Vector2D :=
  ⟨v.x1 + (c * t) * v.x2, v.x2⟩

/-- The position shears compose by addition of their parameters. -/
theorem quadraticPositionShear_add (a t s : ℝ) (v : Vector2D) :
    quadraticPositionShear a (t + s) v =
      quadraticPositionShear a t (quadraticPositionShear a s v) := by
  cases v <;> simp [quadraticPositionShear] <;> ring

/-- Parameter zero is the identity position shear. -/
theorem quadraticPositionShear_zero (a : ℝ) (v : Vector2D) :
    quadraticPositionShear a 0 v = v := by
  cases v
  simp [quadraticPositionShear]

/-- The momentum shears compose by addition of their parameters. -/
theorem quadraticMomentumShear_add (c t s : ℝ) (v : Vector2D) :
    quadraticMomentumShear c (t + s) v =
      quadraticMomentumShear c t (quadraticMomentumShear c s v) := by
  cases v <;> simp [quadraticMomentumShear] <;> ring

/-- Parameter zero is the identity momentum shear. -/
theorem quadraticMomentumShear_zero (c : ℝ) (v : Vector2D) :
    quadraticMomentumShear c 0 v = v := by
  cases v
  simp [quadraticMomentumShear]

/-- The position shear preserves the phase-space symplectic area. -/
theorem quadraticPositionShear_preserves_omega (a t : ℝ)
    (x y : Vector2D) :
    omega (quadraticPositionShear a t x) (quadraticPositionShear a t y) = omega x y := by
  simp [omega, quadraticPositionShear]
  ring

/-- The momentum shear preserves the phase-space symplectic area. -/
theorem quadraticMomentumShear_preserves_omega (c t : ℝ)
    (x y : Vector2D) :
    omega (quadraticMomentumShear c t x) (quadraticMomentumShear c t y) = omega x y := by
  simp [omega, quadraticMomentumShear]
  ring

/-- Basis vector `e₁`. -/
def e1 : Vector2D := ⟨1, 0⟩

/-- Basis vector `e₂`. -/
def e2 : Vector2D := ⟨0, 1⟩

/-- The symplectic area scales by the determinant. -/
theorem symplectic_area_scales_by_det (L : Matrix2D) (x y : Vector2D) :
    omega (apply L x) (apply L y) = det_2d L * omega x y := by
  unfold omega apply det_2d
  ring

/-- A unit-determinant 2D linear map preserves the symplectic area form. -/
theorem symplectic_area_preserved_of_det_one (L : Matrix2D)
    (hdet : det_2d L = 1) (x y : Vector2D) :
    omega (apply L x) (apply L y) = omega x y := by
  rw [symplectic_area_scales_by_det L x y, hdet, one_mul]

/-- Preserving the symplectic area is equivalent to unit determinant. -/
theorem symplectic_preservation_iff_det_one (L : Matrix2D) :
    (∀ x y : Vector2D, omega (apply L x) (apply L y) = omega x y) ↔ det_2d L = 1 := by
  constructor
  · intro h
    have h' := h e1 e2
    dsimp [e1, e2, omega, apply, det_2d] at h'
    ring_nf at h'
    exact h'
  · intro hdet x y
    calc
      omega (apply L x) (apply L y) = det_2d L * omega x y :=
        symplectic_area_scales_by_det L x y
      _ = omega x y := by rw [hdet, one_mul]

/-- The split involution on the two-dimensional phase-space carrier. -/
def paraK (v : Vector2D) : Vector2D :=
  ⟨v.x1, -v.x2⟩

/-- The neutral bilinear form obtained from `omega` and the split involution. -/
def neutralMetric (x y : Vector2D) : ℝ :=
  omega x (paraK y)


theorem paraK_square (v : Vector2D) :
    paraK (paraK v) = v := by
  cases v
  simp [paraK]


theorem omega_paraK_anti_invariant (x y : Vector2D) :
    omega (paraK x) (paraK y) = -omega x y := by
  unfold omega paraK
  ring


theorem neutralMetric_formula (x y : Vector2D) :
    neutralMetric x y = -(x.x1 * y.x2 + x.x2 * y.x1) := by
  unfold neutralMetric omega paraK
  ring


theorem neutralMetric_symmetric (x y : Vector2D) :
    neutralMetric x y = neutralMetric y x := by
  rw [neutralMetric_formula, neutralMetric_formula]
  ring


theorem neutralMetric_paraK_anti_isometry (x y : Vector2D) :
    neutralMetric (paraK x) (paraK y) = -neutralMetric x y := by
  simp [neutralMetric_formula, paraK]
  ring


theorem neutralMetric_nondegenerate (x : Vector2D)
    (h : ∀ y : Vector2D, neutralMetric x y = 0) :
    x = ⟨0, 0⟩ := by
  have h₁ := h ⟨0, 1⟩
  have h₂ := h ⟨1, 0⟩
  rw [neutralMetric_formula] at h₁ h₂
  norm_num at h₁ h₂
  have hx₁ : x.x1 = 0 := by
    exact h₁
  have hx₂ : x.x2 = 0 := by
    exact h₂
  cases x
  simp_all

end InfoGeometry.Prequantum.LiouvilleCapacity
