/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity

set_option autoImplicit false

/-!
# Finite-dimensional Darboux and skew-Hermitian boundary model for `(4, 4)` Lagrangian rigidity

Owner: `InfoGeometry.Canonical.ProlateBoundaryDarbouxModel`.
Reused owner: `InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity`
(`IsIsotropic`, `IsLagrangian`, `orthogonal`, `unique_lagrangian_containing`).

This module isolates the finite-dimensional linear algebra associated with an
8-dimensional boundary quotient model (`Fin 8 → ℂ`) and its `(4, 4)` Lagrangian
splitting:

1. **Continuity-constraint dimension count (`6 - 2 = 4`):** rank-nullity calculation
   on `Fin 6 → ℂ →ₗ[ℂ] Fin 2 → ℂ` (`continuity_constraint_ker_finrank`).
2. **Complex Darboux coordinate model (`Fin 8 → ℂ`):** alternating nondegenerate
   `ℂ`-bilinear pairing `prolateOmega`, coordinate Fourier involution `prolateFourier`,
   4D kernel `L0_prolate` of `logFluxMap`, and uniqueness `prolate_unique_darboux_lagrangian`
   derived directly from `FiniteDimensionalLagrangianRigidity.unique_lagrangian_containing`.
3. **Skew-Hermitian sesquilinear pairing & real symplectic rigidity:** `prolateSesquiOmega`
   (conjugate-linear in the first slot, `ℂ`-linear in the second, skew-Hermitian), whose
   real part `prolateRealOmega` gives a 16-real-dimensional nondegenerate pairing on `Fin 8 → ℂ`
   for which `L0_prolate.restrictScalars ℝ` is half-dimensional (real dimension `8`) and
   uniquely Lagrangian (`prolate_unique_sesqui_lagrangian`).
4. **Fourfold `(P, Q)` polarization:** idempotent split `P_proj + Q_proj = id` on `Fin 8 → ℂ`
   with Darboux complex structure `J_darboux`, proving `P J P = 0`, `Q J Q = 0`,
   `J = Q J P + P J Q`, `(P J Q) ∘ (Q J P) = -P`, and `{Q J P, P J Q} = -id`.

Scope boundary: this file proves finite-dimensional linear algebra on `Fin 6 → ℂ` and
`Fin 8 → ℂ`. It does **not** construct the differential operator `W_λ` on `L²(ℝ)`,
Frobenius solutions at `±λ`, Weyl limit-circle indices, the analytic Fourier transform,
or the band/time-limiting projections `P_λ, P̂_λ`.
-/

namespace InfoGeometry.Canonical.ProlateBoundaryDarbouxModel

open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity

/-! ## 1. Finite-dimensional `6 - 2 = 4` continuity-constraint dimension count -/

/-- Two linear difference constraints modelling continuity across two cut points
on a 6-dimensional piecewise solution parameter space `Fin 6 → ℂ`. -/
def horizonContinuityConstraint : (Fin 6 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun u := ![u 0 - u 2, u 3 - u 4]
  map_add' u v := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c u := by ext i; fin_cases i <;> simp <;> ring

/-- Surjectivity of `horizonContinuityConstraint`. -/
theorem horizonContinuityConstraint_surjective :
    Function.Surjective horizonContinuityConstraint := by
  intro y
  refine ⟨![y 0, 0, 0, y 1, 0, 0], ?_⟩
  ext i
  fin_cases i <;> simp [horizonContinuityConstraint]

/-- Rank-nullity dimension of `ker horizonContinuityConstraint` is `6 - 2 = 4`. -/
theorem continuity_constraint_ker_finrank :
    Module.finrank ℂ (LinearMap.ker horizonContinuityConstraint) = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker horizonContinuityConstraint
  have hrange : LinearMap.range horizonContinuityConstraint = ⊤ :=
    LinearMap.range_eq_top.mpr horizonContinuityConstraint_surjective
  rw [hrange, finrank_top] at hrn
  simp only [Module.finrank_fin_fun] at hrn
  omega

/-! ## 2. 8D complex Darboux coordinate model (`Fin 8 → ℂ`) -/

/-- Canonical alternating `ℂ`-bilinear Darboux pairing on `Fin 8 → ℂ`, pairing
even coordinates `(0, 2, 4, 6)` with odd coordinates `(1, 3, 5, 7)`. -/
def prolateOmega : (Fin 8 → ℂ) →ₗ[ℂ] Module.Dual ℂ (Fin 8 → ℂ) where
  toFun ξ :=
    { toFun := fun η =>
        (ξ 0 * η 1 - ξ 1 * η 0) + (ξ 2 * η 3 - ξ 3 * η 2) +
        (ξ 4 * η 5 - ξ 5 * η 4) + (ξ 6 * η 7 - ξ 7 * η 6)
      map_add' := fun η₁ η₂ => by simp; ring
      map_smul' := fun c η => by simp; ring }
  map_add' ξ₁ ξ₂ := by ext η; simp; ring
  map_smul' c ξ := by ext η; simp; ring

/-- `prolateOmega` is alternating. -/
theorem prolateOmega_alt (ξ : Fin 8 → ℂ) : prolateOmega ξ ξ = 0 := by
  simp [prolateOmega]; ring

/-- `prolateOmega` is nondegenerate (injective into `Module.Dual ℂ (Fin 8 → ℂ)`). -/
theorem prolateOmega_nondeg : Function.Injective prolateOmega := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have eval_single : ∀ i : Fin 8, prolateOmega ξ (Pi.single i 1) = 0 := fun i => by
    rw [hξ]; rfl
  have h0 : ξ 0 = 0 := by simpa [prolateOmega] using eval_single 1
  have h1 : ξ 1 = 0 := by simpa [prolateOmega] using eval_single 0
  have h2 : ξ 2 = 0 := by simpa [prolateOmega] using eval_single 3
  have h3 : ξ 3 = 0 := by simpa [prolateOmega] using eval_single 2
  have h4 : ξ 4 = 0 := by simpa [prolateOmega] using eval_single 5
  have h5 : ξ 5 = 0 := by simpa [prolateOmega] using eval_single 4
  have h6 : ξ 6 = 0 := by simpa [prolateOmega] using eval_single 7
  have h7 : ξ 7 = 0 := by simpa [prolateOmega] using eval_single 6
  ext i
  fin_cases i <;> assumption

/-- Coordinate involution swapping `(0,1) ↔ (2,3)` and `(4,5) ↔ (6,7)`. -/
def prolateFourier : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun ξ := ![ξ 2, ξ 3, ξ 0, ξ 1, ξ 6, ξ 7, ξ 4, ξ 5]
  map_add' ξ η := by ext i; fin_cases i <;> simp
  map_smul' c ξ := by ext i; fin_cases i <;> simp

/-- `prolateFourier` is an involution. -/
theorem prolateFourier_involutive : prolateFourier ∘ₗ prolateFourier = LinearMap.id := by
  ext ξ i
  fin_cases i <;> simp [prolateFourier]

/-- `prolateFourier` preserves `prolateOmega`. -/
theorem prolateFourier_symplectic (ξ η : Fin 8 → ℂ) :
    prolateOmega (prolateFourier ξ) (prolateFourier η) = prolateOmega ξ η := by
  simp [prolateOmega, prolateFourier]
  ring

/-- Projection onto the four odd coordinate functionals `(ξ 1, ξ 3, ξ 5, ξ 7)`. -/
def logFluxMap : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ξ := ![ξ 1, ξ 3, ξ 5, ξ 7]
  map_add' ξ η := by ext i; fin_cases i <;> simp
  map_smul' c ξ := by ext i; fin_cases i <;> simp

/-- `logFluxMap` is surjective. -/
theorem logFluxMap_surjective : Function.Surjective logFluxMap := by
  intro y
  refine ⟨![0, y 0, 0, y 1, 0, y 2, 0, y 3], ?_⟩
  ext i
  fin_cases i <;> simp [logFluxMap]

/-- Coordinate Lagrangian subspace `L0_prolate = ker logFluxMap`. -/
def L0_prolate : Submodule ℂ (Fin 8 → ℂ) :=
  LinearMap.ker logFluxMap

/-- Membership characterization for `L0_prolate`. -/
theorem mem_L0_iff (ξ : Fin 8 → ℂ) :
    ξ ∈ L0_prolate ↔ ξ 1 = 0 ∧ ξ 3 = 0 ∧ ξ 5 = 0 ∧ ξ 7 = 0 := by
  simp only [L0_prolate, LinearMap.mem_ker, logFluxMap, LinearMap.coe_mk, AddHom.coe_mk,
    funext_iff, Pi.zero_apply, Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]

/-- `L0_prolate` has complex dimension `4`. -/
theorem L0_finrank : Module.finrank ℂ L0_prolate = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker logFluxMap
  have hrange : LinearMap.range logFluxMap = ⊤ :=
    LinearMap.range_eq_top.mpr logFluxMap_surjective
  rw [hrange, finrank_top] at hrn
  simp only [Module.finrank_fin_fun] at hrn
  change 4 + Module.finrank ℂ L0_prolate = 8 at hrn
  omega

/-- `L0_prolate` is `prolateOmega`-isotropic. -/
theorem L0_isotropic : IsIsotropic prolateOmega L0_prolate := by
  intro ξ hξ
  rw [mem_orthogonal_iff]
  intro η hη
  rcases (mem_L0_iff ξ).mp hξ with ⟨hξ1, hξ3, hξ5, hξ7⟩
  rcases (mem_L0_iff η).mp hη with ⟨hη1, hη3, hη5, hη7⟩
  simp [prolateOmega, hξ1, hξ3, hξ5, hξ7, hη1, hη3, hη5, hη7]

/-- `L0_prolate` is invariant under `prolateFourier`. -/
theorem L0_fourier_invariant :
    ∀ ξ ∈ L0_prolate, prolateFourier ξ ∈ L0_prolate := by
  intro ξ hξ
  rcases (mem_L0_iff ξ).mp hξ with ⟨h1, h3, h5, h7⟩
  rw [mem_L0_iff]
  simp [prolateFourier, h1, h3, h5, h7]

/-- `L0_prolate` equals the span of the even standard basis vectors `{e₀, e₂, e₄, e₆}`. -/
theorem L0_eq_span_even_basis :
    L0_prolate = Submodule.span ℂ
      {Pi.single (0 : Fin 8) (1 : ℂ), Pi.single 2 1, Pi.single 4 1, Pi.single 6 1} := by
  apply le_antisymm
  · intro ξ hξ
    rcases (mem_L0_iff ξ).mp hξ with ⟨h1, h3, h5, h7⟩
    have hdecomp : ξ =
        ξ 0 • Pi.single (0 : Fin 8) (1 : ℂ) +
        ξ 2 • Pi.single 2 1 +
        ξ 4 • Pi.single 4 1 +
        ξ 6 • Pi.single 6 1 := by
      ext i
      fin_cases i <;> simp [h1, h3, h5, h7]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro v (rfl | rfl | rfl | rfl) <;> rw [SetLike.mem_coe, mem_L0_iff] <;> simp

/-- Every `prolateOmega`-Lagrangian subspace of `Fin 8 → ℂ` containing `{e₀, e₂, e₄, e₆}`
equals `L0_prolate` (via `FiniteDimensionalLagrangianRigidity.unique_lagrangian_containing`). -/
theorem prolate_unique_darboux_lagrangian (L : Submodule ℂ (Fin 8 → ℂ))
    (hL_lag : IsLagrangian prolateOmega L)
    (h0 : Pi.single (0 : Fin 8) (1 : ℂ) ∈ L)
    (h2 : Pi.single (2 : Fin 8) (1 : ℂ) ∈ L)
    (h4 : Pi.single (4 : Fin 8) (1 : ℂ) ∈ L)
    (h6 : Pi.single (6 : Fin 8) (1 : ℂ) ∈ L) :
    L = L0_prolate := by
  have hcontain : L0_prolate ≤ L := by
    rw [L0_eq_span_even_basis, Submodule.span_le]
    rintro v (rfl | rfl | rfl | rfl)
    · exact h0
    · exact h2
    · exact h4
    · exact h6
  have hdim : 2 * Module.finrank ℂ L0_prolate = Module.finrank ℂ (Fin 8 → ℂ) := by
    rw [L0_finrank, Module.finrank_fin_fun]
  exact unique_lagrangian_containing prolateOmega prolateOmega_nondeg L0_isotropic hdim hL_lag
    hcontain

/-! ### Falsification boundary for unconditional uniqueness

The finite boundary model has many Lagrangians. The uniqueness theorem above
is only uniqueness among Lagrangians containing the specified even-coordinate
subspace; dimension and isotropy alone do not select a unique extension. -/

/-- Projection onto the four even coordinates. -/
def evenCoordinateMap : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun ξ := ![ξ 0, ξ 2, ξ 4, ξ 6]
  map_add' ξ η := by ext i; fin_cases i <;> simp
  map_smul' c ξ := by ext i; fin_cases i <;> simp

/-- The complementary, odd-coordinate subspace in the Darboux model. -/
def L1_prolate : Submodule ℂ (Fin 8 → ℂ) := LinearMap.ker evenCoordinateMap

theorem evenCoordinateMap_surjective : Function.Surjective evenCoordinateMap := by
  intro y
  refine ⟨![y 0, 0, y 1, 0, y 2, 0, y 3, 0], ?_⟩
  ext i
  fin_cases i <;> simp [evenCoordinateMap]

theorem mem_L1_prolate_iff (ξ : Fin 8 → ℂ) :
    ξ ∈ L1_prolate ↔ ξ 0 = 0 ∧ ξ 2 = 0 ∧ ξ 4 = 0 ∧ ξ 6 = 0 := by
  simp [L1_prolate, evenCoordinateMap, funext_iff, Fin.forall_fin_succ]

theorem L1_prolate_finrank : Module.finrank ℂ L1_prolate = 4 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker evenCoordinateMap
  have hrange : LinearMap.range evenCoordinateMap = ⊤ :=
    LinearMap.range_eq_top.mpr evenCoordinateMap_surjective
  rw [hrange, finrank_top] at hrn
  simp only [Module.finrank_fin_fun] at hrn
  change 4 + Module.finrank ℂ L1_prolate = 8 at hrn
  omega

theorem L1_prolate_isotropic : IsIsotropic prolateOmega L1_prolate := by
  intro ξ hξ
  rw [mem_orthogonal_iff]
  intro η hη
  rcases mem_L1_prolate_iff ξ |>.mp hξ with ⟨hξ0, hξ2, hξ4, hξ6⟩
  rcases mem_L1_prolate_iff η |>.mp hη with ⟨hη0, hη2, hη4, hη6⟩
  simp [prolateOmega, hξ0, hξ2, hξ4, hξ6, hη0, hη2, hη4, hη6]

theorem L1_prolate_isLagrangian : IsLagrangian prolateOmega L1_prolate := by
  have hdim : 2 * Module.finrank ℂ L1_prolate = Module.finrank ℂ (Fin 8 → ℂ) := by
    rw [L1_prolate_finrank, Module.finrank_fin_fun]
  exact isLagrangian_of_isotropic_of_half_dimension prolateOmega prolateOmega_nondeg
    L1_prolate_isotropic hdim

theorem L0_prolate_ne_L1_prolate : L0_prolate ≠ L1_prolate := by
  intro h
  have heven : Pi.single (0 : Fin 8) (1 : ℂ) ∈ L0_prolate := by
    rw [mem_L0_iff]
    simp
  have hodd : Pi.single (0 : Fin 8) (1 : ℂ) ∈ L1_prolate := by
    rw [← h]
    exact heven
  have hzero := (mem_L1_prolate_iff _).mp hodd |>.1
  norm_num [Pi.single_apply] at hzero

/-- The coordinate boundary form has two distinct Lagrangian subspaces. This
refutes a claim of uniqueness among all Lagrangians; it does not assert that
both subspaces arise from a particular analytic operator extension. -/
theorem prolate_model_has_distinct_lagrangians :
    IsLagrangian prolateOmega L0_prolate ∧
    IsLagrangian prolateOmega L1_prolate ∧ L0_prolate ≠ L1_prolate := by
  have hL0 : IsLagrangian prolateOmega L0_prolate := by
    have hdim : 2 * Module.finrank ℂ L0_prolate = Module.finrank ℂ (Fin 8 → ℂ) := by
      rw [L0_finrank, Module.finrank_fin_fun]
    exact isLagrangian_of_isotropic_of_half_dimension prolateOmega prolateOmega_nondeg
      L0_isotropic hdim
  exact ⟨hL0, L1_prolate_isLagrangian, L0_prolate_ne_L1_prolate⟩

/-! ## 3. Skew-Hermitian sesquilinear boundary form & real symplectic rigidity -/

/-- Skew-Hermitian sesquilinear Darboux pairing on `Fin 8 → ℂ`, conjugate-linear in `ξ`
and `ℂ`-linear in `η`, matching the form signature of `⟨W_max ξ, η⟩ - ⟨ξ, W_max η⟩`. -/
def prolateSesquiOmega (ξ η : Fin 8 → ℂ) : ℂ :=
  (starRingEnd ℂ (ξ 0) * η 1 - starRingEnd ℂ (ξ 1) * η 0) +
  (starRingEnd ℂ (ξ 2) * η 3 - starRingEnd ℂ (ξ 3) * η 2) +
  (starRingEnd ℂ (ξ 4) * η 5 - starRingEnd ℂ (ξ 5) * η 4) +
  (starRingEnd ℂ (ξ 6) * η 7 - starRingEnd ℂ (ξ 7) * η 6)

/-- `prolateSesquiOmega` is skew-Hermitian: `Ω(ξ, η) = -conj(Ω(η, ξ))`. -/
theorem prolateSesquiOmega_skewHermitian (ξ η : Fin 8 → ℂ) :
    prolateSesquiOmega ξ η = -starRingEnd ℂ (prolateSesquiOmega η ξ) := by
  simp only [prolateSesquiOmega, map_add, map_sub, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  ring

/-- `prolateSesquiOmega` is invariant under `prolateFourier`. -/
theorem prolateSesquiOmega_fourier (ξ η : Fin 8 → ℂ) :
    prolateSesquiOmega (prolateFourier ξ) (prolateFourier η) = prolateSesquiOmega ξ η := by
  simp [prolateSesquiOmega, prolateFourier]
  ring

/-- Real symplectic pairing `ξ ↦ (η ↦ Re (prolateSesquiOmega ξ η))` on `Fin 8 → ℂ`
viewed as a 16-real-dimensional vector space. -/
noncomputable def prolateRealOmega : (Fin 8 → ℂ) →ₗ[ℝ] Module.Dual ℝ (Fin 8 → ℂ) where
  toFun ξ :=
    { toFun := fun η => (prolateSesquiOmega ξ η).re
      map_add' := fun η₁ η₂ => by
        simp [prolateSesquiOmega, Complex.add_re]; ring
      map_smul' := fun r η => by
        simp [prolateSesquiOmega, mul_sub, mul_add]
        ring }
  map_add' ξ₁ ξ₂ := by
    ext η
    simp [prolateSesquiOmega]
    ring
  map_smul' r ξ := by
    ext η
    simp [prolateSesquiOmega]
    ring

/-- `prolateRealOmega` is nondegenerate over `ℝ`. -/
theorem prolateRealOmega_nondeg : Function.Injective prolateRealOmega := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have eval_single : ∀ (i : Fin 8) (c : ℂ), prolateRealOmega ξ (Pi.single i c) = 0 :=
    fun i c => by rw [hξ]; rfl
  have hre : ∀ i : Fin 8, (prolateSesquiOmega ξ (Pi.single i (1 : ℂ))).re = 0 :=
    fun i => eval_single i 1
  have him : ∀ i : Fin 8, (prolateSesquiOmega ξ (Pi.single i Complex.I)).re = 0 :=
    fun i => eval_single i Complex.I
  have e0 : ξ 0 = 0 := by
    have hr := hre 1
    have hi := him 1
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e1 : ξ 1 = 0 := by
    have hr := hre 0
    have hi := him 0
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e2 : ξ 2 = 0 := by
    have hr := hre 3
    have hi := him 3
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e3 : ξ 3 = 0 := by
    have hr := hre 2
    have hi := him 2
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e4 : ξ 4 = 0 := by
    have hr := hre 5
    have hi := him 5
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e5 : ξ 5 = 0 := by
    have hr := hre 4
    have hi := him 4
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e6 : ξ 6 = 0 := by
    have hr := hre 7
    have hi := him 7
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  have e7 : ξ 7 = 0 := by
    have hr := hre 6
    have hi := him 6
    simp [prolateSesquiOmega] at hr hi
    exact Complex.ext (by simpa using hr) (by simpa using hi)
  ext i
  fin_cases i <;> assumption

/-- `L0_prolate` viewed as an `ℝ`-subspace has real dimension `8`. -/
theorem L0_real_finrank :
    Module.finrank ℝ (L0_prolate.restrictScalars ℝ) = 8 := by
  have h := Module.finrank_mul_finrank ℝ ℂ L0_prolate
  rw [Complex.finrank_real_complex, L0_finrank] at h
  change Module.finrank ℝ L0_prolate = 8
  omega

/-- `L0_prolate` is `prolateRealOmega`-isotropic over `ℝ`. -/
theorem L0_real_isotropic :
    IsIsotropic prolateRealOmega (L0_prolate.restrictScalars ℝ) := by
  intro ξ hξ
  rw [mem_orthogonal_iff]
  intro η hη
  rcases (mem_L0_iff ξ).mp hξ with ⟨hξ1, hξ3, hξ5, hξ7⟩
  rcases (mem_L0_iff η).mp hη with ⟨hη1, hη3, hη5, hη7⟩
  simp [prolateRealOmega, prolateSesquiOmega, hξ1, hξ3, hξ5, hξ7, hη1, hη3, hη5, hη7]

/-- Every `prolateRealOmega`-Lagrangian `ℝ`-subspace (in particular, any `ℂ`-subspace
which is maximal isotropic for the skew-Hermitian pairing `prolateSesquiOmega`)
containing `L0_prolate` equals `L0_prolate.restrictScalars ℝ`. -/
theorem prolate_unique_sesqui_lagrangian (L : Submodule ℝ (Fin 8 → ℂ))
    (hL_lag : IsLagrangian prolateRealOmega L)
    (hcontain : L0_prolate.restrictScalars ℝ ≤ L) :
    L = L0_prolate.restrictScalars ℝ := by
  have hdim_amb : Module.finrank ℝ (Fin 8 → ℂ) = 16 := by
    have h := Module.finrank_mul_finrank ℝ ℂ (Fin 8 → ℂ)
    rw [Complex.finrank_real_complex, Module.finrank_fin_fun] at h
    simpa using h.symm
  have hdim : 2 * Module.finrank ℝ (L0_prolate.restrictScalars ℝ) =
      Module.finrank ℝ (Fin 8 → ℂ) := by
    rw [L0_real_finrank, hdim_amb]
  exact unique_lagrangian_containing prolateRealOmega prolateRealOmega_nondeg
    L0_real_isotropic hdim hL_lag hcontain

/-! ## 4. Fourfold `(P, Q)` polarization and Darboux block identities -/

/-- Orthogonal projection `P` onto the even-coordinate Lagrangian `L0_prolate`. -/
def P_proj : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun ξ i := match i with
    | 0 => ξ 0
    | 1 => 0
    | 2 => ξ 2
    | 3 => 0
    | 4 => ξ 4
    | 5 => 0
    | 6 => ξ 6
    | 7 => 0
  map_add' ξ η := by ext i; fin_cases i <;> simp
  map_smul' c ξ := by ext i; fin_cases i <;> simp

/-- Complementary projection `Q = id - P` onto the odd-coordinate complement `L0*`. -/
def Q_proj : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) :=
  LinearMap.id - P_proj

/-- Canonical Darboux complex structure `J` representing `prolateOmega`:
maps `e_{2k} ↦ e_{2k+1}` and `e_{2k+1} ↦ -e_{2k}`, so `J² = -id`. -/
def J_darboux : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) where
  toFun ξ i := match i with
    | 0 => -ξ 1
    | 1 => ξ 0
    | 2 => -ξ 3
    | 3 => ξ 2
    | 4 => -ξ 5
    | 5 => ξ 4
    | 6 => -ξ 7
    | 7 => ξ 6
  map_add' ξ η := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c ξ := by ext i; fin_cases i <;> simp

/-- `P` is idempotent. -/
theorem P_proj_idem : P_proj ∘ₗ P_proj = P_proj := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> rfl

/-- `Q` is idempotent. -/
theorem Q_proj_idem : Q_proj ∘ₗ Q_proj = Q_proj := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [Q_proj, P_proj]

/-- `P ∘ Q = 0`. -/
theorem P_comp_Q : P_proj ∘ₗ Q_proj = 0 := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [Q_proj, P_proj]

/-- `Q ∘ P = 0`. -/
theorem Q_comp_P : Q_proj ∘ₗ P_proj = 0 := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [Q_proj, P_proj]

/-- `P + Q = id`. -/
theorem P_add_Q : P_proj + Q_proj = LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  simp [Q_proj]

/-- `J_darboux² = -id`. -/
theorem J_darboux_sq : J_darboux ∘ₗ J_darboux = -LinearMap.id := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [J_darboux]

/-- `range P_proj = L0_prolate`. -/
theorem range_P_eq_L0 : LinearMap.range P_proj = L0_prolate := by
  apply le_antisymm
  · rintro _ ⟨ξ, rfl⟩
    rw [mem_L0_iff]
    simp [P_proj]
  · intro ξ hξ
    rcases (mem_L0_iff ξ).mp hξ with ⟨h1, h3, h5, h7⟩
    refine ⟨ξ, ?_⟩
    ext i
    fin_cases i <;> simp [P_proj, h1, h3, h5, h7]

/-- The fourfold block decomposition `A = P J P`, `B = Q J P`, `C = P J Q`, `D = Q J Q`. -/
def blockA : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) := P_proj ∘ₗ J_darboux ∘ₗ P_proj
def blockB : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) := Q_proj ∘ₗ J_darboux ∘ₗ P_proj
def blockC : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) := P_proj ∘ₗ J_darboux ∘ₗ Q_proj
def blockD : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ) := Q_proj ∘ₗ J_darboux ∘ₗ Q_proj

/-- `A = P J P = 0` (exact isotropy of `L0_prolate`). -/
theorem blockA_eq_zero : blockA = 0 := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [blockA, P_proj, J_darboux]

/-- `D = Q J Q = 0` (exact isotropy of the complementary Lagrangian `L0*`). -/
theorem blockD_eq_zero : blockD = 0 := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [blockD, Q_proj, P_proj, J_darboux]

/-- Pure off-diagonal splitting `J = B + C`. -/
theorem J_eq_blockB_add_blockC : J_darboux = blockB + blockC := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [blockB, blockC, Q_proj, P_proj, J_darboux]

/-- Perspectival round-trip `C ∘ B = -P`. -/
theorem blockC_comp_blockB : blockC ∘ₗ blockB = -P_proj := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [blockB, blockC, Q_proj, P_proj, J_darboux]

/-- Dual round-trip `B ∘ C = -Q`. -/
theorem blockB_comp_blockC : blockB ∘ₗ blockC = -Q_proj := by
  refine LinearMap.ext fun ξ => funext fun i => ?_
  fin_cases i <;> simp [blockB, blockC, Q_proj, P_proj, J_darboux]

/-- Anticommutator `{B, C} = B C + C B = -id` (note coefficient `-1`, not `-2`, on `ℰ = L₀ ⊕ L₀*`). -/
theorem anticommutator_BC : blockB ∘ₗ blockC + blockC ∘ₗ blockB = -LinearMap.id := by
  rw [blockB_comp_blockC, blockC_comp_blockB]
  refine LinearMap.ext fun ξ => funext fun i => ?_
  simp [Q_proj]
  ring

/-- Commutator `[B, C] = B C - C B = P - Q`. -/
theorem commutator_BC : blockB ∘ₗ blockC - blockC ∘ₗ blockB = P_proj - Q_proj := by
  rw [blockB_comp_blockC, blockC_comp_blockB]
  refine LinearMap.ext fun ξ => funext fun i => ?_
  simp [Q_proj]
  ring

end InfoGeometry.Canonical.ProlateBoundaryDarbouxModel
