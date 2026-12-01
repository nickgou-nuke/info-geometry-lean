/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic.Abel

/-!
# Coframe boundary polarization

The two reference-dependent boundary expressions of Fernández--Rodrigues,
arXiv:0909.4472v4, equations (443), (444), and (450), on the native exterior algebra of
the dual module. Contraction uses evaluation by an actual vector. The algebraic
identity holds for arbitrary momenta; degree-two momenta give the boundary
two-forms used in the paper. No integration, field equation, or asymptotic
condition is assumed or constructed here.
-/

noncomputable section

namespace InfoGeometry.Geometry.CoframeBoundaryPolarization

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Boundary expression with the coframe used as control variable. -/
def coframeBoundary (Z : V) (q q₀ : Module.Dual R V)
    (p p₀ : ExteriorAlgebra R (Module.Dual R V)) :
    ExteriorAlgebra R (Module.Dual R V) :=
  q Z • (p - p₀) +
    ExteriorAlgebra.ι R (q - q₀) *
      CliffordAlgebra.contractLeft (Module.Dual.eval R V Z) p₀

/-- Boundary expression with the momentum used as control variable. -/
def momentumBoundary (Z : V) (q q₀ : Module.Dual R V)
    (p p₀ : ExteriorAlgebra R (Module.Dual R V)) :
    ExteriorAlgebra R (Module.Dual R V) :=
  q₀ Z • (p - p₀) +
    ExteriorAlgebra.ι R (q - q₀) *
      CliffordAlgebra.contractLeft (Module.Dual.eval R V Z) p

/-- The polarization gap is contraction of the exterior product of the two
reference deviations, with the degree-one Leibniz sign retained. -/
theorem boundary_difference (Z : V) (q q₀ : Module.Dual R V)
    (p p₀ : ExteriorAlgebra R (Module.Dual R V)) :
    coframeBoundary Z q q₀ p p₀ - momentumBoundary Z q q₀ p p₀ =
      CliffordAlgebra.contractLeft (Module.Dual.eval R V Z)
        (ExteriorAlgebra.ι R (q - q₀) * (p - p₀)) := by
  unfold coframeBoundary momentumBoundary
  rw [CliffordAlgebra.contractLeft_ι_mul]
  simp only [map_sub, Module.Dual.eval_apply, LinearMap.sub_apply,
    sub_smul, mul_sub]
  abel

/-- The two control choices agree exactly when the contraction of the
reference-deviation product vanishes. -/
theorem coframeBoundary_eq_momentumBoundary_iff (Z : V)
    (q q₀ : Module.Dual R V) (p p₀ : ExteriorAlgebra R (Module.Dual R V)) :
    coframeBoundary Z q q₀ p p₀ = momentumBoundary Z q q₀ p p₀ ↔
      CliffordAlgebra.contractLeft (Module.Dual.eval R V Z)
        (ExteriorAlgebra.ι R (q - q₀) * (p - p₀)) = 0 := by
  rw [← boundary_difference, sub_eq_zero]

@[simp]
theorem coframeBoundary_self (Z : V) (q : Module.Dual R V)
    (p : ExteriorAlgebra R (Module.Dual R V)) :
    coframeBoundary Z q q p p = 0 := by
  simp [coframeBoundary]

@[simp]
theorem momentumBoundary_self (Z : V) (q : Module.Dual R V)
    (p : ExteriorAlgebra R (Module.Dual R V)) :
    momentumBoundary Z q q p p = 0 := by
  simp [momentumBoundary]

/-- Matching either member of the reference pair removes the polarization gap. -/
theorem boundary_eq_of_reference_match (Z : V) (q q₀ : Module.Dual R V)
    (p p₀ : ExteriorAlgebra R (Module.Dual R V)) (h : q = q₀ ∨ p = p₀) :
    coframeBoundary Z q q₀ p p₀ = momentumBoundary Z q q₀ p p₀ := by
  apply (coframeBoundary_eq_momentumBoundary_iff Z q q₀ p p₀).2
  rcases h with rfl | rfl <;> simp

/-- The boundary polarization identity commutes with the finite sum over
coframe indices used in the paper. -/
theorem sum_boundary_difference {ι : Type*} (s : Finset ι) (Z : V)
    (q q₀ : ι → Module.Dual R V)
    (p p₀ : ι → ExteriorAlgebra R (Module.Dual R V)) :
    (∑ i ∈ s, coframeBoundary Z (q i) (q₀ i) (p i) (p₀ i)) -
        (∑ i ∈ s, momentumBoundary Z (q i) (q₀ i) (p i) (p₀ i)) =
      CliffordAlgebra.contractLeft (Module.Dual.eval R V Z)
        (∑ i ∈ s, ExteriorAlgebra.ι R (q i - q₀ i) * (p i - p₀ i)) := by
  rw [← Finset.sum_sub_distrib]
  simp only [boundary_difference, map_sum]

end InfoGeometry.Geometry.CoframeBoundaryPolarization
