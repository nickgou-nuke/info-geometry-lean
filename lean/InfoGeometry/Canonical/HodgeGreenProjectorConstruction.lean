/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import InfoGeometry.Canonical.DrazinCommutant
import InfoGeometry.Canonical.DrazinSpectralFittingBridge
import InfoGeometry.Canonical.HodgeHelmholtzKreinDecomposition
set_option autoImplicit false

namespace InfoGeometry.Canonical.HodgeGreenProjectorConstruction

open Drazin HodgeHelmholtzKreinDecomposition

section Ring

variable {Algebra : Type*} [Ring Algebra]

theorem exact_coexact_product_zero (differential codifferential green : Algebra)
    (codifferential_sq : codifferential * codifferential = 0)
    (commutes : green * codifferential = codifferential * green) :
    (differential * codifferential * green) * (codifferential * differential * green) = 0 := by
  calc
    (differential * codifferential * green) * (codifferential * differential * green) =
        differential * (codifferential * (green * codifferential)) * differential * green := by
      noncomm_ring
    _ = differential * (codifferential * (codifferential * green)) * differential * green := by
      rw [commutes]
    _ = differential * (codifferential * codifferential) * green * differential * green := by
      noncomm_ring
    _ = 0 := by rw [codifferential_sq]; simp

theorem exact_projector_idempotent (differential codifferential green : Algebra)
    (codifferential_sq : codifferential * codifferential = 0)
    (commutes : green * codifferential = codifferential * green)
    (reflexive : green * (differential * codifferential + codifferential * differential) * green =
      green) :
    (differential * codifferential * green) * (differential * codifferential * green) =
      differential * codifferential * green := by
  have resolution :
      (differential * codifferential * green) *
        (differential * codifferential * green + codifferential * differential * green) =
      differential * codifferential * green := by
    calc
      _ = (differential * codifferential) *
          (green * (differential * codifferential + codifferential * differential) * green) := by
        noncomm_ring
      _ = _ := by rw [reflexive]
  rw [mul_add, exact_coexact_product_zero differential codifferential green
    codifferential_sq commutes, add_zero] at resolution
  exact resolution

end Ring

section Module

variable {Scalar Space : Type*} [Ring Scalar] [AddCommGroup Space] [Module Scalar Space]
variable (system : HodgePacket (R := Scalar) (V := Space))
variable (green : Module.End Scalar Space) {index : ℕ}
variable (inverse : IsDrazinInverse system.Δ green index)
variable (commutes_d : green * system.d = system.d * green)
variable (commutes_cod : green * system.δ = system.δ * green)

def decompositionFromGreen :
    HodgePacket.DecompositionPacket (R := Scalar) (V := Space) := by
  let exactProj := system.d * system.δ * green
  let coexactProj := system.δ * system.d * green
  have differential_sq : system.d * system.d = 0 := system.d_sq
  have codifferential_sq : system.δ * system.δ = 0 := system.δ_sq
  have reflexive : green * (system.d * system.δ + system.δ * system.d) * green = green := by
    have hΔ : system.d * system.δ + system.δ * system.d = system.Δ := system.Δ_def.symm
    rw [hΔ]
    exact inverse.idempotent
  have exact_sq : exactProj * exactProj = exactProj :=
    exact_projector_idempotent system.d system.δ green codifferential_sq commutes_cod reflexive
  have coexact_sq : coexactProj * coexactProj = coexactProj :=
    exact_projector_idempotent system.δ system.d green differential_sq commutes_d
      (by simpa only [add_comm] using reflexive)
  have cross : exactProj * coexactProj = 0 :=
    exact_coexact_product_zero system.d system.δ green codifferential_sq commutes_cod
  have reverse_cross : coexactProj * exactProj = 0 :=
    exact_coexact_product_zero system.δ system.d green differential_sq commutes_d
  refine {
    Pex := exactProj
    Pcoex := coexactProj
    Pharm := 1 - (exactProj + coexactProj)
    Pex_idem := exact_sq
    Pcoex_idem := coexact_sq
    Pharm_idem := ?_
    Pex_Pcoex_zero := cross
    Pcoex_Pex_zero := reverse_cross
    Pex_Pharm_zero := ?_
    Pharm_Pex_zero := ?_
    Pcoex_Pharm_zero := ?_
    Pharm_Pcoex_zero := ?_
    partition_unity := ?_ }
  · change (1 - (exactProj + coexactProj)) * (1 - (exactProj + coexactProj)) = _
    noncomm_ring [exact_sq, coexact_sq, cross, reverse_cross]
  · change exactProj * (1 - (exactProj + coexactProj)) = 0
    rw [mul_sub, mul_one, mul_add, exact_sq, cross, add_zero, sub_self]
  · change (1 - (exactProj + coexactProj)) * exactProj = 0
    rw [sub_mul, one_mul, add_mul, exact_sq, reverse_cross, add_zero, sub_self]
  · change coexactProj * (1 - (exactProj + coexactProj)) = 0
    rw [mul_sub, mul_one, mul_add, reverse_cross, coexact_sq, zero_add, sub_self]
  · change (1 - (exactProj + coexactProj)) * coexactProj = 0
    rw [sub_mul, one_mul, add_mul, cross, coexact_sq, zero_add, sub_self]
  · noncomm_ring

theorem harmonic_projector_eq_drazin :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm =
      IsDrazinInverse.complementaryProjection system.Δ green := by
  change 1 - (system.d * system.δ * green + system.δ * system.d * green) = _
  simp only [IsDrazinInverse.complementaryProjection, IsDrazinInverse.projection,
    system.Δ_def, add_mul]
  rfl

/-- The harmonic projector commutes with the differential under the Green
operator commutation hypothesis used to construct the Hodge decomposition.
This is an algebraic reducing statement for `d`; it does not assert
self-adjointness or Hilbert-space orthogonality. -/
theorem harmonic_projector_commutes_d :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm * system.d =
      system.d * (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  have hd2 : system.d * system.d = 0 := system.d_sq
  change
    (1 - (system.d * system.δ * green + system.δ * system.d * green)) * system.d =
      system.d * (1 - (system.d * system.δ * green + system.δ * system.d * green))
  have h₁ : system.d * system.δ * green * system.d =
      system.d * system.δ * system.d * green := by
    calc
      system.d * system.δ * green * system.d =
          system.d * system.δ * (green * system.d) := by noncomm_ring
      _ = system.d * system.δ * (system.d * green) := by rw [commutes_d]
      _ = system.d * system.δ * system.d * green := by noncomm_ring
  have h₂ : system.δ * system.d * green * system.d = 0 := by
    calc
      system.δ * system.d * green * system.d =
          system.δ * system.d * (green * system.d) := by noncomm_ring
      _ = system.δ * system.d * (system.d * green) := by rw [commutes_d]
      _ = system.δ * (system.d * system.d) * green := by noncomm_ring
      _ = 0 := by rw [hd2]; simp
  have h₃ : system.d * system.d * system.δ * green = 0 := by
    rw [hd2]
    simp
  calc
    _ = system.d - system.d * system.δ * green * system.d -
        system.δ * system.d * green * system.d := by noncomm_ring
    _ = system.d - system.d * system.δ * system.d * green := by rw [h₁, h₂]; noncomm_ring
    _ = system.d - system.d * system.d * system.δ * green -
        system.d * system.δ * system.d * green := by rw [h₃]; noncomm_ring
    _ = _ := by noncomm_ring

/-- The harmonic projector commutes with the codifferential under the Green
operator commutation hypothesis used to construct the Hodge decomposition.
This is an algebraic reducing statement for `δ`, without an adjoint claim. -/
theorem harmonic_projector_commutes_cod :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm * system.δ =
      system.δ * (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  have hδ2 : system.δ * system.δ = 0 := system.δ_sq
  change
    (1 - (system.d * system.δ * green + system.δ * system.d * green)) * system.δ =
      system.δ * (1 - (system.d * system.δ * green + system.δ * system.d * green))
  have h₁ : system.d * system.δ * green * system.δ = 0 := by
    calc
      system.d * system.δ * green * system.δ =
          system.d * system.δ * (green * system.δ) := by noncomm_ring
      _ = system.d * system.δ * (system.δ * green) := by rw [commutes_cod]
      _ = system.d * (system.δ * system.δ) * green := by noncomm_ring
      _ = 0 := by rw [hδ2]; simp
  have h₂ : system.δ * system.d * green * system.δ =
      system.δ * system.d * system.δ * green := by
    calc
      system.δ * system.d * green * system.δ =
          system.δ * system.d * (green * system.δ) := by noncomm_ring
      _ = system.δ * system.d * (system.δ * green) := by rw [commutes_cod]
      _ = system.δ * system.d * system.δ * green := by noncomm_ring
  have h₃ : system.δ * system.δ * system.d * green = 0 := by
    calc
      system.δ * system.δ * system.d * green =
          (system.δ * system.δ) * system.d * green := by noncomm_ring
      _ = 0 := by rw [hδ2]; simp
  calc
    _ = system.δ - system.d * system.δ * green * system.δ -
        system.δ * system.d * green * system.δ := by noncomm_ring
    _ = system.δ - system.δ * system.d * system.δ * green := by rw [h₁, h₂]; noncomm_ring
    _ = system.δ - system.δ * system.d * system.δ * green -
        system.δ * system.δ * system.d * green := by rw [h₃]; noncomm_ring
    _ = _ := by noncomm_ring

/-- The image of the constructed harmonic projector is invariant under the
differential. This is the concrete projector-range form of the preceding
commutation law. -/
theorem harmonic_range_invariant_under_d (state : Space)
    (hstate : state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm) :
    system.d state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  rcases hstate with ⟨source, rfl⟩
  refine ⟨system.d source, ?_⟩
  have h := congrArg (fun f : Module.End Scalar Space => f source)
    (harmonic_projector_commutes_d system green inverse commutes_d commutes_cod)
  simpa [Module.End.mul_apply] using h

/-- The image of the constructed harmonic projector is invariant under the
codifferential, under its matching Green commutation hypothesis. -/
theorem harmonic_range_invariant_under_cod (state : Space)
    (hstate : state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm) :
    system.δ state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  rcases hstate with ⟨source, rfl⟩
  refine ⟨system.δ source, ?_⟩
  have h := congrArg (fun f : Module.End Scalar Space => f source)
    (harmonic_projector_commutes_cod system green inverse commutes_d commutes_cod)
  simpa [Module.End.mul_apply] using h

/-- Any endomorphism commuting with the Hodge Laplacian commutes with the
harmonic projector defined by the chosen Drazin inverse. This is the algebraic
spectral-projector statement; it does not assert self-adjointness or
orthogonality. -/
theorem harmonic_projector_commutes_of_laplacian_commutes
    (T : Module.End Scalar Space)
    (hTΔ : T * system.Δ = system.Δ * T) :
    T * (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm =
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm * T := by
  rw [harmonic_projector_eq_drazin]
  have hTG : T * green = green * T :=
    (DrazinCommutant.inverse_commutes_of_commutes inverse T hTΔ.symm).symm
  change T * (1 - system.Δ * green) = (1 - system.Δ * green) * T
  rw [mul_sub, sub_mul, mul_one, one_mul]
  rw [show T * (system.Δ * green) = (system.Δ * green) * T by
    calc
      T * (system.Δ * green) = (T * system.Δ) * green := by noncomm_ring
      _ = (system.Δ * T) * green := by rw [hTΔ]
      _ = system.Δ * (T * green) := by noncomm_ring
      _ = system.Δ * (green * T) := by rw [hTG]
      _ = (system.Δ * green) * T := by noncomm_ring]

/-- The harmonic range is invariant under every endomorphism commuting with
the Laplacian. -/
theorem harmonic_range_invariant_of_laplacian_commutes
    (T : Module.End Scalar Space)
    (hTΔ : T * system.Δ = system.Δ * T) (state : Space)
    (hstate : state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm) :
    T state ∈ LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  rcases hstate with ⟨source, rfl⟩
  refine ⟨T source, ?_⟩
  have h := congrArg (fun f : Module.End Scalar Space => f source)
    (harmonic_projector_commutes_of_laplacian_commutes
      system green inverse commutes_d commutes_cod T hTΔ)
  simpa [Module.End.mul_apply] using h.symm

/-- The kernel of the harmonic projector is invariant under every endomorphism
commuting with the Laplacian. Together with range invariance this is the
algebraic reducing decomposition associated to the constructed projector. -/
theorem harmonic_projector_kernel_invariant_of_laplacian_commutes
    (T : Module.End Scalar Space)
    (hTΔ : T * system.Δ = system.Δ * T) (state : Space)
    (hstate : state ∈ LinearMap.ker
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm) :
    T state ∈ LinearMap.ker
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm := by
  rw [LinearMap.mem_ker] at hstate ⊢
  have hcomm := harmonic_projector_commutes_of_laplacian_commutes
    system green inverse commutes_d commutes_cod T hTΔ
  have happly := congrArg (fun f : Module.End Scalar Space => f state) hcomm
  have hzero := congrArg T hstate
  rw [Module.End.mul_apply, Module.End.mul_apply] at happly
  rw [hzero] at happly
  simpa using happly.symm

theorem exact_component_mem_range (state : Space) :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pex state ∈
      LinearMap.range system.d :=
  ⟨system.δ (green state), rfl⟩

theorem coexact_component_mem_range (state : Space) :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pcoex state ∈
      LinearMap.range system.δ :=
  ⟨system.d (green state), rfl⟩

theorem harmonic_component_mem_power_kernel (state : Space) :
    (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm state ∈
      LinearMap.ker (system.Δ ^ index) := by
  rw [harmonic_projector_eq_drazin]
  exact LinearMap.congr_fun
    (IsDrazinInverse.power_mul_complementaryProjection_eq_zero inverse) state

theorem harmonic_projector_range_eq_power_kernel :
    LinearMap.range
      (decompositionFromGreen system green inverse commutes_d commutes_cod).Pharm =
      LinearMap.ker (system.Δ ^ index) := by
  apply Submodule.ext
  intro state
  constructor
  · rintro ⟨source, rfl⟩
    exact harmonic_component_mem_power_kernel system green inverse commutes_d commutes_cod source
  · intro in_kernel
    have green_zero : green state = 0 :=
      DrazinSpectralFittingBridge.drazin_annihilates_nilpotent inverse state in_kernel
    refine ⟨state, ?_⟩
    rw [harmonic_projector_eq_drazin]
    change (1 - system.Δ * green) state = state
    simp [Module.End.mul_apply, green_zero]

theorem harmonic_projector_range_eq_kernel
    (group_inverse : IsDrazinInverse system.Δ green 1) :
    LinearMap.range
      (decompositionFromGreen system green group_inverse commutes_d commutes_cod).Pharm =
      LinearMap.ker system.Δ := by
  apply Submodule.ext
  intro state
  constructor
  · rintro ⟨source, rfl⟩
    rw [LinearMap.mem_ker]
    have hΔP : system.Δ *
        (decompositionFromGreen system green group_inverse commutes_d commutes_cod).Pharm = 0 := by
      rw [harmonic_projector_eq_drazin]
      simpa only [pow_one] using
        (IsDrazinInverse.power_mul_complementaryProjection_eq_zero group_inverse)
    have h := congrArg (fun f : Module.End Scalar Space => f source) hΔP
    simpa [Module.End.mul_apply] using h
  · intro hΔstate
    rw [LinearMap.mem_ker] at hΔstate
    have hgreen : green state = 0 := by
      apply DrazinSpectralFittingBridge.drazin_annihilates_nilpotent
        group_inverse state
      simpa only [pow_one, Module.End.smul_def] using hΔstate
    refine ⟨state, ?_⟩
    rw [harmonic_projector_eq_drazin]
    change (1 - system.Δ * green) state = state
    simp [Module.End.mul_apply, hgreen]

end Module

end InfoGeometry.Canonical.HodgeGreenProjectorConstruction
