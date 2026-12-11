/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
set_option autoImplicit false

/-!
# Finite-dimensional Lagrangian rigidity

For a finite-dimensional vector space with a nondegenerate bilinear pairing,
the orthogonal complement of a subspace has complementary dimension. Hence a
half-dimensional isotropic subspace equals its orthogonal complement and is
the unique self-orthogonal subspace containing it.

These are linear-algebraic results. An application to a differential operator
requires a separately constructed boundary space, pairing, and domain map.
-/

namespace InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity

section FiniteDimensional

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Restrict the second argument of a bilinear pairing to a subspace. -/
def restrictPairing (ω : V →ₗ[K] Module.Dual K V) (S : Submodule K V) :
    V →ₗ[K] Module.Dual K S where
  toFun v := (ω v).comp S.subtype
  map_add' v w := by ext s; simp
  map_smul' c v := by ext s; simp

/-- The left orthogonal complement determined by `ω`. -/
def orthogonal (ω : V →ₗ[K] Module.Dual K V) (S : Submodule K V) :
    Submodule K V := LinearMap.ker (restrictPairing ω S)

/-- Membership in the left orthogonal complement is vanishing of the pairing
against every vector in the subspace. -/
theorem mem_orthogonal_iff (ω : V →ₗ[K] Module.Dual K V)
    (S : Submodule K V) (v : V) :
    v ∈ orthogonal ω S ↔ ∀ w ∈ S, ω v w = 0 := by
  simp only [orthogonal, LinearMap.mem_ker, restrictPairing,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff,
    LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply,
    Subtype.forall]

/-- Orthogonal complement reverses subspace inclusion. -/
theorem orthogonal_antitone (ω : V →ₗ[K] Module.Dual K V)
    {S T : Submodule K V} (hST : S ≤ T) : orthogonal ω T ≤ orthogonal ω S := by
  intro v hv
  rw [mem_orthogonal_iff] at hv ⊢
  exact fun w hw => hv w (hST hw)

/-- An isotropic subspace is contained in its orthogonal complement. -/
def IsIsotropic (ω : V →ₗ[K] Module.Dual K V) (S : Submodule K V) : Prop :=
  S ≤ orthogonal ω S

/-- A subspace is Lagrangian for `ω` when it equals its left orthogonal complement. -/
def IsLagrangian (ω : V →ₗ[K] Module.Dual K V) (S : Submodule K V) : Prop :=
  S = orthogonal ω S

/-- For an injective pairing map `ω : V → V*`, restriction to `S` is surjective. -/
theorem restrictPairing_surjective (ω : V →ₗ[K] Module.Dual K V)
    (hω : Function.Injective ω) (S : Submodule K V) [FiniteDimensional K V] :
    Function.Surjective (restrictPairing ω S) := by
  intro f
  obtain ⟨fExt, hfExt⟩ := LinearMap.exists_extend f
  have hω_surj : Function.Surjective ω := by
    have hker : LinearMap.ker ω = ⊥ := LinearMap.ker_eq_bot.mpr hω
    have hrank := LinearMap.finrank_range_add_finrank_ker ω
    rw [hker, finrank_bot, add_zero,
      ← Subspace.dual_finrank_eq (K := K) (V := V)] at hrank
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq hrank)
  obtain ⟨v, hv⟩ := hω_surj fExt
  refine ⟨v, ?_⟩
  ext s
  change (ω v) s = f s
  rw [hv]
  exact LinearMap.congr_fun hfExt s

/-- Orthogonality dimension formula for a nondegenerate pairing. -/
theorem finrank_add_finrank_orthogonal
    (ω : V →ₗ[K] Module.Dual K V) (hω : Function.Injective ω)
    (S : Submodule K V) [FiniteDimensional K V] :
    Module.finrank K S + Module.finrank K (orthogonal ω S) =
      Module.finrank K V := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (restrictPairing ω S)
  have hrange : LinearMap.range (restrictPairing ω S) = ⊤ :=
    LinearMap.range_eq_top.mpr (restrictPairing_surjective ω hω S)
  rw [hrange, finrank_top, Subspace.dual_finrank_eq] at hrank
  exact hrank

/-- A half-dimensional isotropic subspace is Lagrangian. -/
theorem isLagrangian_of_isotropic_of_half_dimension
    (ω : V →ₗ[K] Module.Dual K V) (hω : Function.Injective ω)
    {S : Submodule K V} (hS : IsIsotropic ω S) [FiniteDimensional K V]
    (hhalf : 2 * Module.finrank K S = Module.finrank K V) :
    IsLagrangian ω S := by
  have hdim := finrank_add_finrank_orthogonal ω hω S
  have heq : Module.finrank K S = Module.finrank K (orthogonal ω S) := by
    have h2 : 2 * Module.finrank K S =
        Module.finrank K S + Module.finrank K (orthogonal ω S) :=
      hhalf.trans hdim.symm
    omega
  exact Submodule.eq_of_le_of_finrank_eq hS heq

/-- If `S₀` is half-dimensional and isotropic, every Lagrangian containing it
equals `S₀`. -/
theorem unique_lagrangian_containing
    (ω : V →ₗ[K] Module.Dual K V) (hω : Function.Injective ω)
    {S₀ S : Submodule K V} (hS₀ : IsIsotropic ω S₀) [FiniteDimensional K V]
    (hhalf : 2 * Module.finrank K S₀ = Module.finrank K V)
    (hS : IsLagrangian ω S) (hcontain : S₀ ≤ S) : S = S₀ := by
  have hS₀lag : S₀ = orthogonal ω S₀ :=
    isLagrangian_of_isotropic_of_half_dimension ω hω hS₀ hhalf
  have hle : S ≤ S₀ := by
    calc
      S = orthogonal ω S := hS
      _ ≤ orthogonal ω S₀ := orthogonal_antitone ω hcontain
      _ = S₀ := hS₀lag.symm
  exact le_antisymm hle hcontain

end FiniteDimensional

end InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
