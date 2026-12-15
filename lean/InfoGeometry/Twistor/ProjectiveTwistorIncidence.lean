/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projectivization.Subspace
import Mathlib.Basic.Real.Basic

/-!
# Real projective incidence of matrix graphs

For a real `2 × 2` matrix `X`, the graph `π ↦ (Xπ, π)` is a two-dimensional
linear subspace of a four-dimensional real vector space. Its projectivization
is a copy of the real projective line inside real projective three-space.

The intersection criterion is an actual statement about Mathlib's native
`Projectivization` quotient: the two projective lines meet if and only if
`det (X - Y) = 0`. This is real split incidence geometry; no complex scalar or
identification with a Lorentzian space of signature `(1, 3)` is used.
-/

noncomputable section

open scoped Matrix LinearAlgebra.Projectivization

namespace InfoGeometry.Twistor.ProjectiveTwistorIncidence

abbrev Spinor := Fin 2 → ℝ
abbrev TwistorSpace := Spinor × Spinor
abbrev Point := Matrix (Fin 2) (Fin 2) ℝ
abbrev ProjectiveSpinor := ℙ ℝ Spinor
abbrev ProjectiveTwistor := ℙ ℝ TwistorSpace

/-- The real graph embedding with unchanged primary spinor. -/
def incidenceLinearMap (X : Point) : Spinor →ₗ[ℝ] TwistorSpace :=
  (Matrix.toLin' X).prod (LinearMap.id : Spinor →ₗ[ℝ] Spinor)

@[simp] theorem incidenceLinearMap_apply (X : Point) (π : Spinor) :
    incidenceLinearMap X π = (X *ᵥ π, π) := rfl

theorem incidenceLinearMap_injective (X : Point) :
    Function.Injective (incidenceLinearMap X) := by
  intro π ρ h
  exact congrArg Prod.snd h

theorem incidenceLinearMap_ne_zero (X : Point) {π : Spinor} (hπ : π ≠ 0) :
    incidenceLinearMap X π ≠ 0 := by
  intro h
  exact hπ (congrArg Prod.snd h)

/-- The native submodule consisting of all incident vectors. -/
def incidencePlane (X : Point) : Submodule ℝ TwistorSpace :=
  LinearMap.range (incidenceLinearMap X)

@[simp] theorem mem_incidencePlane_iff (X : Point) (Z : TwistorSpace) :
    Z ∈ incidencePlane X ↔ Z.1 = X *ᵥ Z.2 := by
  constructor
  · rintro ⟨π, rfl⟩
    rfl
  · intro h
    exact ⟨Z.2, Prod.ext h.symm rfl⟩

/-- This graph is a genuine two-dimensional plane. -/
theorem incidencePlane_finrank (X : Point) :
    Module.finrank ℝ (incidencePlane X) = 2 := by
  change Module.finrank ℝ (LinearMap.range (incidenceLinearMap X)) = 2
  calc
    Module.finrank ℝ (LinearMap.range (incidenceLinearMap X)) =
        Module.finrank ℝ Spinor :=
      LinearMap.finrank_range_of_inj (f := incidenceLinearMap X)
        (incidenceLinearMap_injective X)
    _ = 2 := Module.finrank_fin_fun ℝ

/-- The graph embedding descends to Mathlib's projective quotient. -/
def projectiveIncidenceMap (X : Point) : ProjectiveSpinor → ProjectiveTwistor :=
  Projectivization.map (incidenceLinearMap X) (incidenceLinearMap_injective X)

@[simp] theorem projectiveIncidenceMap_mk (X : Point) (π : Spinor) (hπ : π ≠ 0) :
    projectiveIncidenceMap X (Projectivization.mk ℝ π hπ) =
      Projectivization.mk ℝ (incidenceLinearMap X π)
        (incidenceLinearMap_ne_zero X hπ) := rfl

theorem projectiveIncidenceMap_injective (X : Point) :
    Function.Injective (projectiveIncidenceMap X) :=
  Projectivization.map_injective (incidenceLinearMap X) (incidenceLinearMap_injective X)

/-- The native projective subspace corresponding to the incidence plane. -/
def projectiveIncidenceSubspace (X : Point) : Projectivization.Subspace ℝ TwistorSpace :=
  (incidencePlane X).projectivization

/-- The point set of the native projective incidence subspace. -/
def projectiveLine (X : Point) : Set ProjectiveTwistor :=
  projectiveIncidenceSubspace X

theorem mem_projectiveLine_iff_submodule_le (X : Point) (p : ProjectiveTwistor) :
    p ∈ projectiveLine X ↔ p.submodule ≤ incidencePlane X :=
  Submodule.mem_projectivization_iff_submodule_le (incidencePlane X) p

@[simp] theorem mk_mem_projectiveLine_iff (X : Point) (Z : TwistorSpace) (hZ : Z ≠ 0) :
    Projectivization.mk ℝ Z hZ ∈ projectiveLine X ↔ Z ∈ incidencePlane X :=
  Submodule.mk_mem_projectivization_iff (incidencePlane X) hZ

theorem projectiveIncidenceMap_mem (X : Point) (p : ProjectiveSpinor) :
    projectiveIncidenceMap X p ∈ projectiveLine X := by
  refine Projectivization.ind (p := p) ?_
  intro π hπ
  rw [projectiveIncidenceMap_mk, mk_mem_projectiveLine_iff]
  exact ⟨π, rfl⟩

/-- The subspace definition and the quotient-map image define the same line. -/
theorem projectiveLine_eq_range (X : Point) :
    projectiveLine X = Set.range (projectiveIncidenceMap X) := by
  ext p
  constructor
  · intro hp
    induction p using Projectivization.ind with
    | h Z hZ =>
      rw [mk_mem_projectiveLine_iff] at hp
      rcases hp with ⟨π, hπ⟩
      have hπ₀ : π ≠ 0 := by
        intro hz
        apply hZ
        rw [← hπ, hz, map_zero]
      refine ⟨Projectivization.mk ℝ π hπ₀, ?_⟩
      rw [projectiveIncidenceMap_mk]
      subst Z
      rfl
  · rintro ⟨p, rfl⟩
    exact projectiveIncidenceMap_mem X p

/-- Native determinant/kernel criterion, specialized to the real spinor carrier. -/
theorem det_zero_iff_exists_nonzero_kernel (X : Point) :
    X.det = 0 ↔ ∃ π : Spinor, π ≠ 0 ∧ X *ᵥ π = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.symm

/-- The two real projective incidence lines intersect exactly at singular separation. -/
theorem projectiveLine_intersection_nonempty_iff (X Y : Point) :
    (projectiveLine X ∩ projectiveLine Y).Nonempty ↔ (X - Y).det = 0 := by
  constructor
  · rintro ⟨p, hX, hY⟩
    induction p using Projectivization.ind with
    | h Z hZ =>
      rw [mk_mem_projectiveLine_iff, mem_incidencePlane_iff] at hX hY
      have hπ : Z.2 ≠ 0 := by
        intro hz
        apply hZ
        apply Prod.ext
        · simpa [hz] using hX
        · exact hz
      apply (det_zero_iff_exists_nonzero_kernel (X - Y)).2
      refine ⟨Z.2, hπ, ?_⟩
      rw [Matrix.sub_mulVec, ← hX, ← hY, sub_self]
  · intro hdet
    obtain ⟨π, hπ, hker⟩ :=
      (det_zero_iff_exists_nonzero_kernel (X - Y)).1 hdet
    refine ⟨Projectivization.mk ℝ (incidenceLinearMap X π)
      (incidenceLinearMap_ne_zero X hπ), ?_, ?_⟩
    · rw [mk_mem_projectiveLine_iff]
      exact ⟨π, rfl⟩
    · rw [mk_mem_projectiveLine_iff, mem_incidencePlane_iff]
      change X *ᵥ π = Y *ᵥ π
      exact sub_eq_zero.mp (by simpa only [Matrix.sub_mulVec] using hker)

end InfoGeometry.Twistor.ProjectiveTwistorIncidence
