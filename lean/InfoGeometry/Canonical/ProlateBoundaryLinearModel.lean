/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
set_option autoImplicit false

/-!
# Eight-coordinate boundary linear model

This module instantiates finite-dimensional Lagrangian rigidity on an explicit
eight-coordinate complex vector space. The coordinates encode four value slots
and four flux slots. The resulting uniqueness theorem is about this linear
model; a differential-operator realization requires a map from the operator's
maximal-domain quotient into this model that preserves the Green pairing.
-/

namespace InfoGeometry.Canonical.ProlateBoundaryLinearModel

open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity

@[reducible] def BoundaryData := Fin 8 → ℂ

/-- The standard alternating bilinear form pairing four value coordinates
with their four corresponding flux coordinates. -/
def boundaryPairing : BoundaryData →ₗ[ℂ] Module.Dual ℂ BoundaryData where
  toFun ξ :=
    { toFun := fun η =>
        (ξ 0 * η 1 - ξ 1 * η 0) + (ξ 2 * η 3 - ξ 3 * η 2) +
        (ξ 4 * η 5 - ξ 5 * η 4) + (ξ 6 * η 7 - ξ 7 * η 6)
      map_add' := by intro η ζ; simp; ring
      map_smul' := by intro c η; simp; ring }
  map_add' := by intro ξ ζ; apply LinearMap.ext; intro η; simp; ring
  map_smul' := by intro c ξ; apply LinearMap.ext; intro η; simp; ring

/-- The coordinate pairing is alternating. -/
theorem boundaryPairing_alternating (ξ : BoundaryData) :
    boundaryPairing ξ ξ = 0 := by
  simp [boundaryPairing]
  ring

/-- Nondegeneracy of the coordinate pairing. -/
theorem boundaryPairing_injective : Function.Injective boundaryPairing := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have eval (i : Fin 8) : boundaryPairing ξ (Pi.single i 1) = 0 := by
    have h := LinearMap.congr_fun hξ (Pi.single i 1)
    simpa using h
  have h0 : ξ 0 = 0 := by simpa [boundaryPairing] using eval 1
  have h1 : ξ 1 = 0 := by simpa [boundaryPairing] using eval 0
  have h2 : ξ 2 = 0 := by simpa [boundaryPairing] using eval 3
  have h3 : ξ 3 = 0 := by simpa [boundaryPairing] using eval 2
  have h4 : ξ 4 = 0 := by simpa [boundaryPairing] using eval 5
  have h5 : ξ 5 = 0 := by simpa [boundaryPairing] using eval 4
  have h6 : ξ 6 = 0 := by simpa [boundaryPairing] using eval 7
  have h7 : ξ 7 = 0 := by simpa [boundaryPairing] using eval 6
  ext i
  fin_cases i <;> assumption

/-- Coordinate permutation modeling the Fourier action on the boundary data. -/
def boundaryFourier : BoundaryData →ₗ[ℂ] BoundaryData where
  toFun ξ := ![ξ 2, ξ 3, ξ 0, ξ 1, ξ 6, ξ 7, ξ 4, ξ 5]
  map_add' := by intro ξ η; ext i; fin_cases i <;> simp
  map_smul' := by intro c ξ; ext i; fin_cases i <;> simp

theorem boundaryFourier_involutive : boundaryFourier ∘ₗ boundaryFourier = LinearMap.id := by
  ext ξ i
  fin_cases i <;> simp [boundaryFourier]

theorem boundaryFourier_preserves_pairing (ξ η : BoundaryData) :
    boundaryPairing (boundaryFourier ξ) (boundaryFourier η) = boundaryPairing ξ η := by
  simp [boundaryPairing, boundaryFourier]
  ring

/-- The four flux coordinates. -/
def fluxCoordinates : BoundaryData →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ξ := ![ξ 1, ξ 3, ξ 5, ξ 7]
  map_add' := by intro ξ ζ; ext i; fin_cases i <;> simp
  map_smul' := by intro c ξ; ext i; fin_cases i <;> simp

/-- The zero-flux subspace of the coordinate model. -/
def zeroFlux : Submodule ℂ BoundaryData := LinearMap.ker fluxCoordinates

theorem fluxCoordinates_surjective : Function.Surjective fluxCoordinates := by
  intro y
  refine ⟨![0, y 0, 0, y 1, 0, y 2, 0, y 3], ?_⟩
  ext i
  fin_cases i <;> simp [fluxCoordinates]

theorem zeroFlux_finrank : Module.finrank ℂ zeroFlux = 4 := by
  have hrank := LinearMap.finrank_range_add_finrank_ker fluxCoordinates
  have hrange : LinearMap.range fluxCoordinates = ⊤ :=
    LinearMap.range_eq_top.mpr fluxCoordinates_surjective
  rw [hrange, finrank_top] at hrank
  simp only [Module.finrank_fin_fun] at hrank
  change 4 + Module.finrank ℂ zeroFlux = 8 at hrank
  omega

theorem mem_zeroFlux_iff (ξ : BoundaryData) :
    ξ ∈ zeroFlux ↔ ξ 1 = 0 ∧ ξ 3 = 0 ∧ ξ 5 = 0 ∧ ξ 7 = 0 := by
  simp only [zeroFlux, LinearMap.mem_ker, fluxCoordinates,
    LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply,
    Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff,
    and_true]

theorem zeroFlux_isotropic : IsIsotropic boundaryPairing zeroFlux := by
  intro ξ hξ
  rw [mem_orthogonal_iff]
  intro η hη
  rcases (mem_zeroFlux_iff ξ).mp hξ with ⟨hξ1, hξ3, hξ5, hξ7⟩
  rcases (mem_zeroFlux_iff η).mp hη with ⟨hη1, hη3, hη5, hη7⟩
  simp [boundaryPairing, hξ1, hξ3, hξ5, hξ7, hη1, hη3, hη5, hη7]

theorem boundaryFourier_preserves_zeroFlux :
    ∀ ξ ∈ zeroFlux, boundaryFourier ξ ∈ zeroFlux := by
  intro ξ hξ
  rcases (mem_zeroFlux_iff ξ).mp hξ with ⟨h1, h3, h5, h7⟩
  rw [mem_zeroFlux_iff]
  simp [boundaryFourier, h1, h3, h5, h7]

theorem zeroFlux_eq_span_valueCoordinates :
    zeroFlux = Submodule.span ℂ
      {Pi.single (0 : Fin 8) (1 : ℂ), Pi.single 2 1,
       Pi.single 4 1, Pi.single 6 1} := by
  apply le_antisymm
  · intro ξ hξ
    rcases (mem_zeroFlux_iff ξ).mp hξ with ⟨h1, h3, h5, h7⟩
    have hdecomp : ξ =
        ξ 0 • Pi.single (0 : Fin 8) (1 : ℂ) + ξ 2 • Pi.single 2 1 +
        ξ 4 • Pi.single 4 1 + ξ 6 • Pi.single 6 1 := by
      ext i
      fin_cases i <;> simp [h1, h3, h5, h7]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl | rfl | rfl) <;>
      rw [SetLike.mem_coe, mem_zeroFlux_iff] <;> simp

/-- In the eight-coordinate model, every self-orthogonal subspace containing
the four value-coordinate vectors is exactly the zero-flux subspace. -/
theorem unique_lagrangian_extension (L : Submodule ℂ BoundaryData)
    (hL : IsLagrangian boundaryPairing L)
    (h0 : Pi.single (0 : Fin 8) (1 : ℂ) ∈ L)
    (h2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ L)
    (h4 : Pi.single (4 : Fin 8) (1 : ℂ) ∈ L)
    (h6 : Pi.single (6 : Fin 8) (1 : ℂ) ∈ L) :
    L = zeroFlux := by
  have hcontain : zeroFlux ≤ L := by
    rw [zeroFlux_eq_span_valueCoordinates, Submodule.span_le]
    rintro v (rfl | rfl | rfl | rfl)
    · exact h0
    · exact h2
    · exact h4
    · exact h6
  have hhalf : 2 * Module.finrank ℂ zeroFlux = Module.finrank ℂ BoundaryData := by
    rw [zeroFlux_finrank, Module.finrank_fin_fun]
  exact unique_lagrangian_containing boundaryPairing boundaryPairing_injective
    zeroFlux_isotropic hhalf hL hcontain

end InfoGeometry.Canonical.ProlateBoundaryLinearModel
