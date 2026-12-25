/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import InfoGeometry.Canonical.ProlateDeficiencyDimension
import InfoGeometry.Canonical.ProlatePhaseSpacePositivity
import InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-!
# Canonical Self-Adjoint Prolate Extension and Boundary Symmetries

Owner: `InfoGeometry.Canonical.ProlateCanonicalExtension`.
Reused owners:
* `InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary`
* `InfoGeometry.Canonical.ProlateDifferentialOperator`
* `InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors`
* `InfoGeometry.Canonical.ProlateBoundaryLinearIndependence`
* `InfoGeometry.Canonical.ProlateDeficiencyDimension`
* `InfoGeometry.Canonical.ProlateBoundaryDarbouxModel`
* `InfoGeometry.Canonical.ProlatePhaseSpacePositivity`

## Results formalized in this owner

* `W_sa_isSelfAdjoint` proves self-adjointness of the boundary extension defined from
  `L0_analytic`.
* `mem_W_sa_domain_iff_lagrangeGreen_zero` gives its four Lagrange–Green boundary
  conditions, and `mem_W_sa_domain_iff_logFlux_zero` gives the corresponding coordinates
  for the explicitly constructed Darboux basis.
* `darbouxTuple_linearIndependent` and `prolateDarbouxEquiv_intertwines` prove the basis
  independence and boundary-form identity directly.
* `W_sa_fourier`, `W_sa_reflect`, `W_sa_timeProj`, and `W_sa_bandProj` prove operator
  commutation on the extension domain.
* `prolateSchwartz_quadratic_form`, `prolateSchwartz_symbol_energy_identity`,
  `W_sa_timeProj_schwartz_nonneg`, `W_sa_bandProj_schwartz_nonneg`, and
  `prolate_eigenspace_invariance` connect `W_sa` with the Connes–Moscovici
  phase-space Hamiltonian `phaseHamiltonian` and eigenspace symmetry.

This file does not identify the log-flux coordinates with pointwise endpoint limits or
assert compact resolvent / spectral discreteness.
-/

noncomputable section

namespace InfoGeometry.Canonical.ProlateCanonicalExtension

open MeasureTheory LinearPMap Filter
open FourierTransform
open scoped Topology InnerProductSpace ComplexConjugate
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
open InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary
open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
open InfoGeometry.Canonical.ProlateDifferentialOperator
open InfoGeometry.Canonical.ProlateFourierAndBoundaryVectors
open InfoGeometry.Canonical.ProlateBoundaryLinearIndependence
open InfoGeometry.Canonical.ProlateDeficiencyDimension
open InfoGeometry.Canonical.ProlateBoundaryDarbouxModel
open InfoGeometry.Canonical.ProlatePhaseSpacePositivity

local notation "𝓢" => SchwartzMap ℝ ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure ℝ)

/-! ## 1. Canonical self-adjoint extension `W_sa` and Green-orthogonality domain characterization -/

/-- The canonical boundary extension `W_sa` of `prolateWMin lam` defined by
`L0_analytic lam hl`. -/
def W_sa (lam : ℝ) (hl : 0 < lam) : L² →ₗ.[ℂ] L² :=
  boundaryExtension (prolateWMin lam) (L0_analytic lam hl)

theorem W_min_le_W_sa (lam : ℝ) (hl : 0 < lam) :
    prolateWMin lam ≤ W_sa lam hl :=
  le_boundaryExtension (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
    (L0_analytic lam hl)

theorem W_sa_le_W_max (lam : ℝ) (hl : 0 < lam) :
    W_sa lam hl ≤ prolateWMax lam := by
  refine ⟨fun x hx => mem_wmax_of_wminAdjoint ((boundaryExtension_le_adjoint _ _).1 hx), ?_⟩
  intro x y hxy
  have hy_adj : (y : L²) ∈ (prolateWMin lam)†.domain := mem_wminAdjoint_of_wmax y.2
  have h1 := @(boundaryExtension_le_adjoint (prolateWMin lam) (L0_analytic lam hl)).2
    x ⟨(y : L²), hy_adj⟩ hxy
  exact h1.trans (wminAdjoint_eq_wmax ⟨(y : L²), hy_adj⟩ y.2)

theorem boundaryForm_eq_zero_of_re_forall {lam : ℝ}
    (u v : BoundarySpace (prolateWMin lam))
    (hre : ∀ c : ℂ,
      (boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam) u (c • v)).re = 0) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u v = 0 := by
  have hr : (boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u v).re = 0 := by
    simpa using hre 1
  have hi : (boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u v).im = 0 := by
    have hI := hre Complex.I
    rw [boundaryForm_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_sub, neg_eq_zero] at hI
    exact hI
  exact Complex.ext hr hi

theorem boundaryForm_eq_zero_of_mem_L0 {lam : ℝ} {hl : 0 < lam}
    {u v : BoundarySpace (prolateWMin lam)}
    (hu : u ∈ L0_analytic lam hl) (hv : v ∈ L0_analytic lam hl) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u v = 0 := by
  apply boundaryForm_eq_zero_of_re_forall
  intro c
  have hu' : u ∈ (L0_analytic lam hl).restrictScalars ℝ := hu
  have hv' : c • v ∈ (L0_analytic lam hl).restrictScalars ℝ :=
    (L0_analytic lam hl).smul_mem c hv
  exact (mem_orthogonal_iff _ _ _).mp (L0_analytic_isIsotropic lam hl hu') _ hv'

theorem orthogonal_L0_analytic_eq_L0_analytic (lam : ℝ) (hl : 0 < lam) :
    orthogonal (boundaryRealForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam)) ((L0_analytic lam hl).restrictScalars ℝ) =
      (L0_analytic lam hl).restrictScalars ℝ := by
  have ⟨_, _, hBdyFin, _, _, hBdy8⟩ := prolate_deficiency_dimensions lam hl
  have _ := hBdyFin
  have hBdyRealFin : FiniteDimensional ℝ (BoundarySpace (prolateWMin lam)) :=
    FiniteDimensional.trans ℝ ℂ (BoundarySpace (prolateWMin lam))
  have hRestrEq : Module.finrank ℝ ((L0_analytic lam hl).restrictScalars ℝ) =
      Module.finrank ℝ (L0_analytic lam hl) := by
    let e : ((L0_analytic lam hl).restrictScalars ℝ) ≃ₗ[ℝ] (L0_analytic lam hl) :=
      { toFun := fun x => ⟨x.1, x.2⟩
        invFun := fun x => ⟨x.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have h1 := Module.finrank_mul_finrank ℝ ℂ (L0_analytic lam hl)
  have h2 := Module.finrank_mul_finrank ℝ ℂ (BoundarySpace (prolateWMin lam))
  rw [Complex.finrank_real_complex] at h1 h2
  rw [← hRestrEq, L0_analytic_finrank lam hl] at h1
  rw [hBdy8] at h2
  have hL0R : Module.finrank ℝ ((L0_analytic lam hl).restrictScalars ℝ) = 8 := by
    simpa using h1.symm
  have hBdyR : Module.finrank ℝ (BoundarySpace (prolateWMin lam)) = 16 := by
    simpa using h2.symm
  have hhalf : 2 * Module.finrank ℝ ((L0_analytic lam hl).restrictScalars ℝ) =
      Module.finrank ℝ (BoundarySpace (prolateWMin lam)) := by
    rw [hL0R, hBdyR]
  exact (isLagrangian_of_isotropic_of_half_dimension
    (boundaryRealForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam))
    (boundaryRealForm_nondeg (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) (prolateWMin_isClosed lam))
    (L0_analytic_isIsotropic lam hl) hhalf).symm

theorem W_sa_isSelfAdjoint (lam : ℝ) (hl : 0 < lam) :
    IsSelfAdjoint (W_sa lam hl) := by
  change (W_sa lam hl)† = W_sa lam hl
  have hsym := prolateWMin_isSymmetric lam
  have hd := prolateWMin_hasDenseDomain lam
  have hWS : prolateWMin lam ≤ W_sa lam hl := W_min_le_W_sa lam hl
  have hST : W_sa lam hl ≤ (prolateWMin lam)† :=
    boundaryExtension_le_adjoint (prolateWMin lam) (L0_analytic lam hl)
  have hS_sym : IsSymmetric (W_sa lam hl) := by
    rw [isSymmetric_iff_isIsotropic_boundary hsym hd hWS hST]
    dsimp [W_sa]
    rw [extensionBoundarySubmodule_boundaryExtension hsym hd (L0_analytic lam hl)]
    exact L0_analytic_isIsotropic lam hl
  have hle1 : W_sa lam hl ≤ (W_sa lam hl)† :=
    hS_sym.le_adjoint (hd.mono hWS.1)
  have hle2 : (W_sa lam hl)† ≤ W_sa lam hl := by
    have hadj_le : (W_sa lam hl)† ≤ (prolateWMin lam)† :=
      adjoint_antitone_of_le hd hWS
    refine ⟨?_, ?_⟩
    · intro x hx
      have hx_wmin : x ∈ (prolateWMin lam)†.domain := hadj_le.1 hx
      change x ∈ (boundaryExtension (prolateWMin lam) (L0_analytic lam hl)).domain
      rw [mem_boundaryExtension_domain_iff]
      refine ⟨hx_wmin, ?_⟩
      have horth : boundaryQuot (prolateWMin lam) ⟨x, hx_wmin⟩ ∈
          orthogonal (boundaryRealForm (prolateWMin lam) hsym hd)
            ((L0_analytic lam hl).restrictScalars ℝ) := by
        convert (mem_orthogonal_iff (boundaryRealForm (prolateWMin lam) hsym hd)
          ((L0_analytic lam hl).restrictScalars ℝ)
          (boundaryQuot (prolateWMin lam) ⟨x, hx_wmin⟩)).mpr ?_
        intro u hu
        induction u using Submodule.Quotient.induction_on with
        | _ y =>
          have hyS : (y : L²) ∈ (W_sa lam hl).domain :=
            (mem_boundaryExtension_domain_iff _ _ _).mpr ⟨y.2, hu⟩
          have hy_eq : (prolateWMin lam)† y = W_sa lam hl ⟨(y : L²), hyS⟩ :=
            (@hST.2 ⟨(y : L²), hyS⟩ y rfl).symm
          have hx_eq : (prolateWMin lam)† ⟨x, hx_wmin⟩ = (W_sa lam hl)† ⟨x, hx⟩ :=
            (@hadj_le.2 ⟨x, hx⟩ ⟨x, hx_wmin⟩ rfl).symm
          have hadj_xy := adjoint_isFormalAdjoint (T := W_sa lam hl) (hd.mono hWS.1)
            ⟨x, hx⟩ ⟨(y : L²), hyS⟩
          have hlg : lagrangeGreen (prolateWMin lam) y ⟨x, hx_wmin⟩ = 0 := by
            rw [lagrangeGreen, hy_eq, hx_eq]
            have hadj_conj := congrArg (starRingEnd ℂ) hadj_xy
            rw [inner_conj_symm, inner_conj_symm] at hadj_conj
            exact sub_eq_zero.mpr hadj_conj.symm
          have hform : boundaryForm (prolateWMin lam) hsym hd
              (boundaryQuot (prolateWMin lam)
                (⟨(y : L²), y.2⟩ : (prolateWMin lam)†.domain))
              (boundaryQuot (prolateWMin lam) ⟨x, hx_wmin⟩) = 0 := by
            rw [boundaryForm_mk, hlg]
          have hxy : boundaryForm (prolateWMin lam) hsym hd
              (boundaryQuot (prolateWMin lam) ⟨x, hx_wmin⟩)
              (boundaryQuot (prolateWMin lam) ⟨(y : L²), y.2⟩) = 0 := by
            rw [boundaryForm_skewHermitian, hform]
            simp
          change (boundaryForm (prolateWMin lam) hsym hd
            (boundaryQuot (prolateWMin lam) ⟨x, hx_wmin⟩)
            (boundaryQuot (prolateWMin lam) ⟨(y : L²), y.2⟩)).re = 0
          rw [hxy]
          simp
      rwa [orthogonal_L0_analytic_eq_L0_analytic lam hl] at horth
    · intro x y hxy
      have hy_wmin : (y : L²) ∈ (prolateWMin lam)†.domain := hST.1 y.2
      have h1 := @hadj_le.2 x ⟨(y : L²), hy_wmin⟩ hxy
      have h2 := @hST.2 y ⟨(y : L²), hy_wmin⟩ rfl
      exact h1.trans h2.symm
  exact le_antisymm hle2 hle1

theorem mem_W_sa_domain_iff_boundaryForm_zero (lam : ℝ) (hl : 0 < lam) (ξ : L²) :
    ξ ∈ (W_sa lam hl).domain ↔
      ∃ hξ : ξ ∈ (prolateWMin lam)†.domain,
        ∀ j : Fin 4,
          boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
            (prolateWMin_hasDenseDomain lam)
            (L0_analyticBasis lam hl j) (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 := by
  have hsym := prolateWMin_isSymmetric lam
  have hd := prolateWMin_hasDenseDomain lam
  change ξ ∈ (boundaryExtension (prolateWMin lam) (L0_analytic lam hl)).domain ↔ _
  rw [mem_boundaryExtension_domain_iff]
  constructor
  · rintro ⟨hξ, hmem⟩
    refine ⟨hξ, fun j => ?_⟩
    have hj : L0_analyticBasis lam hl j ∈ L0_analytic lam hl := by
      fin_cases j <;> exact Submodule.subset_span (by simp [L0_analyticBasis])
    exact boundaryForm_eq_zero_of_mem_L0 (hl := hl) hj hmem
  · rintro ⟨hξ, horth⟩
    refine ⟨hξ, ?_⟩
    change boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩ ∈
      (L0_analytic lam hl).restrictScalars ℝ
    rw [← orthogonal_L0_analytic_eq_L0_analytic lam hl]
    have horth : boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩ ∈
        orthogonal (boundaryRealForm (prolateWMin lam) hsym hd)
          ((L0_analytic lam hl).restrictScalars ℝ) := by
      convert (mem_orthogonal_iff (boundaryRealForm (prolateWMin lam) hsym hd)
        ((L0_analytic lam hl).restrictScalars ℝ)
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)).mpr ?_
      intro u hu
      have huL0 : u ∈ L0_analytic lam hl := hu
      have hspan : Submodule.span ℂ (Set.range (L0_analyticBasis lam hl)) = L0_analytic lam hl := by
        have hrange : Set.range (L0_analyticBasis lam hl) =
            {boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl),
             boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl),
             boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl),
             boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl)} := by
          ext v
          simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩; fin_cases i <;> simp [L0_analyticBasis]
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨0, by simp [L0_analyticBasis]⟩
            · exact ⟨1, by simp [L0_analyticBasis]⟩
            · exact ⟨2, by simp [L0_analyticBasis]⟩
            · exact ⟨3, by simp [L0_analyticBasis]⟩
        rw [hrange]; rfl
      have hzero_all : ∀ v ∈ L0_analytic lam hl,
          boundaryForm (prolateWMin lam) hsym hd v
            (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 := by
        intro v hv
        rw [← hspan] at hv
        induction hv using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨j, rfl⟩
          exact horth j
        | zero =>
          have h0 : (0 : BoundarySpace (prolateWMin lam)) =
              (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
          rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
        | add x y _ _ hx hy =>
          rw [boundaryForm_add_left, hx, hy, add_zero]
        | smul c x _ hx =>
          rw [boundaryForm_smul_left, hx, mul_zero]
      have hzero := hzero_all u huL0
      change (boundaryForm (prolateWMin lam) hsym hd
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) u).re = 0
      rw [boundaryForm_skewHermitian, hzero]
      simp
    exact horth

theorem mem_W_sa_domain_iff_lagrangeGreen_zero (lam : ℝ) (hl : 0 < lam) (ξ : L²) :
    ξ ∈ (W_sa lam hl).domain ↔
      ∃ hξ : ξ ∈ (prolateWMax lam).domain,
        lagrangeGreen (prolateWMin lam) (betaPlusWMinDom lam hl)
          ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩ = 0 ∧
        lagrangeGreen (prolateWMin lam) (betaPlusHatWMinDom lam hl)
          ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩ = 0 ∧
        lagrangeGreen (prolateWMin lam) (betaMinusWMinDom lam hl)
          ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩ = 0 ∧
        lagrangeGreen (prolateWMin lam) (betaMinusHatWMinDom lam hl)
          ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩ = 0 := by
  rw [mem_W_sa_domain_iff_boundaryForm_zero lam hl]
  constructor
  · rintro ⟨hξ, h4⟩
    refine ⟨mem_wmax_of_wminAdjoint hξ, ?_, ?_, ?_, ?_⟩
    · have h := h4 0
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 at h
      rw [boundaryForm_mk] at h
      exact h
    · have h := h4 1
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 at h
      rw [boundaryForm_mk] at h
      exact h
    · have h := h4 2
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 at h
      rw [boundaryForm_mk] at h
      exact h
    · have h := h4 3
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) = 0 at h
      rw [boundaryForm_mk] at h
      exact h
  · rintro ⟨hξ, h0, h1, h2, h3⟩
    refine ⟨mem_wminAdjoint_of_wmax hξ, fun j => ?_⟩
    fin_cases j
    · change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩) = 0
      rw [boundaryForm_mk]
      exact h0
    · change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩) = 0
      rw [boundaryForm_mk]
      exact h1
    · change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩) = 0
      rw [boundaryForm_mk]
      exact h2
    · change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl))
        (boundaryQuot (prolateWMin lam) ⟨ξ, mem_wminAdjoint_of_wmax hξ⟩) = 0
      rw [boundaryForm_mk]
      exact h3

/-! ## 2. Explicit Darboux basis and direct log-flux domain characterization -/

private def dualDiagScale (lam : ℝ) (j : Fin 4) : ℂ :=
  if j.1 < 2 then Complex.ofReal (-4 * lam) else Complex.ofReal (-4 * lam ^ 3)

private theorem dualDiagScale_conj (lam : ℝ) (j : Fin 4) :
    starRingEnd ℂ (dualDiagScale lam j) = dualDiagScale lam j := by
  dsimp [dualDiagScale]
  split_ifs <;> simp only [Complex.conj_ofReal]

private theorem dualDiagScale_ne_zero {lam : ℝ} (hl : 0 < lam) (j : Fin 4) :
    dualDiagScale lam j ≠ 0 := by
  dsimp [dualDiagScale]
  split_ifs
  · exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) hl.ne')
  · exact Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hl.ne'))

/-- Normalized dual log-test tuple satisfying `ω(L₀_i, vRaw_j) = δ_{ij}`. -/
def darbouxDualRaw (lam : ℝ) (hl : 0 < lam) (j : Fin 4) :
    BoundarySpace (prolateWMin lam) :=
  (dualDiagScale lam j)⁻¹ • L0_dualTest lam hl j

private theorem boundaryForm_L0_darbouxDualRaw (lam : ℝ) (hl : 0 < lam) (i j : Fin 4) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (L0_analyticBasis lam hl i) (darbouxDualRaw lam hl j) = if i = j then 1 else 0 := by
  rw [darbouxDualRaw, boundaryForm_smul_right, boundaryForm_L0_dual_diag lam hl i j]
  by_cases hij : i = j
  · subst j
    fin_cases i <;> simp [dualDiagScale] <;>
      field_simp [dualDiagScale_ne_zero hl, Complex.ofReal_ne_zero.mpr hl.ne']
  · simp [hij]

/-- Skew-Hermitian Gram–Schmidt Darboux dual basis vectors `(e₁, e₃, e₅, e₇)` satisfying
`ω(L₀_i, dual_j) = δ_{ij}` and `ω(dual_i, dual_j) = 0`. -/
def darbouxDualBasis (lam : ℝ) (hl : 0 < lam) (j : Fin 4) :
    BoundarySpace (prolateWMin lam) :=
  darbouxDualRaw lam hl j -
    ∑ k : Fin 4,
      (-(1 / 2 : ℂ) *
        boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
          (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl k) (darbouxDualRaw lam hl j)) •
      L0_analyticBasis lam hl k

private theorem boundaryForm_sum_right {lam : ℝ} (u : BoundarySpace (prolateWMin lam))
    (s : Finset (Fin 4)) (f : Fin 4 → BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      u (∑ k ∈ s, f k) =
    ∑ k ∈ s, boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u (f k) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : BoundarySpace (prolateWMin lam)) =
        (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
    rw [h0, boundaryForm_smul_right, zero_mul]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_right, ih]

private theorem boundaryForm_sum_left {lam : ℝ} (s : Finset (Fin 4))
    (f : Fin 4 → BoundarySpace (prolateWMin lam)) (v : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (∑ k ∈ s, f k) v =
    ∑ k ∈ s, boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) (f k) v := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : BoundarySpace (prolateWMin lam)) =
        (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
    rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_left, ih]

private theorem boundaryForm_sub_left {lam : ℝ} (x y z : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (x - y) z =
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam) x z -
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam) y z := by
  rw [sub_eq_add_neg, boundaryForm_add_left, show -y = (-1 : ℂ) • y by simp,
    boundaryForm_smul_left]
  rw [show starRingEnd ℂ (-1 : ℂ) = -1 by simp]
  ring

private theorem boundaryForm_sub_right {lam : ℝ} (x y z : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      x (y - z) =
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam) x y -
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam) x z := by
  rw [sub_eq_add_neg, boundaryForm_add_right, show -z = (-1 : ℂ) • z by simp,
    boundaryForm_smul_right]
  simp only [neg_one_mul, ← sub_eq_add_neg]

private theorem boundaryForm_L0_darbouxDual (lam : ℝ) (hl : 0 < lam) (i j : Fin 4) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (L0_analyticBasis lam hl i) (darbouxDualBasis lam hl j) = if i = j then 1 else 0 := by
  rw [darbouxDualBasis, boundaryForm_sub_right, boundaryForm_L0_darbouxDualRaw,
    boundaryForm_sum_right]
  have hzero : ∑ k : Fin 4, boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) (L0_analyticBasis lam hl i)
        ((-(1 / 2 : ℂ) * boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
          (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl k)
          (darbouxDualRaw lam hl j)) • L0_analyticBasis lam hl k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [boundaryForm_smul_right]
    have hi : L0_analyticBasis lam hl i ∈ L0_analytic lam hl := by
      fin_cases i <;> exact Submodule.subset_span (by simp [L0_analyticBasis])
    have hk : L0_analyticBasis lam hl k ∈ L0_analytic lam hl := by
      fin_cases k <;> exact Submodule.subset_span (by simp [L0_analyticBasis])
    rw [boundaryForm_eq_zero_of_mem_L0 (hl := hl) hi hk, mul_zero]
  rw [hzero, sub_zero]

private theorem boundaryForm_darbouxDual_self (lam : ℝ) (hl : 0 < lam) (i j : Fin 4) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (darbouxDualBasis lam hl i) (darbouxDualBasis lam hl j) = 0 := by
  let ω := boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
  let c : Fin 4 → Fin 4 → ℂ := fun k m => -(1 / 2 : ℂ) * ω (darbouxDualRaw lam hl k) (darbouxDualRaw lam hl m)
  have hdual_L0 : ∀ m : Fin 4, ω (darbouxDualBasis lam hl i) (L0_analyticBasis lam hl m) =
      if i = m then -1 else 0 := by
    intro m
    change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) (darbouxDualBasis lam hl i)
      (L0_analyticBasis lam hl m) = _
    rw [boundaryForm_skewHermitian, boundaryForm_L0_darbouxDual lam hl m i]
    by_cases him : i = m
    · subst him; simp
    · simp [him, Ne.symm him]
  have hconj : starRingEnd ℂ (c j i) = -c i j := by
    dsimp [c]
    rw [map_mul, _root_.map_neg, map_div₀, map_one, map_ofNat]
    have hskew := boundaryForm_skewHermitian (prolateWMin lam)
      (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (darbouxDualRaw lam hl j) (darbouxDualRaw lam hl i)
    change ω (darbouxDualRaw lam hl j) (darbouxDualRaw lam hl i) =
      -starRingEnd ℂ (ω (darbouxDualRaw lam hl i) (darbouxDualRaw lam hl j)) at hskew
    rw [hskew]
    simp only [_root_.map_neg, starRingEnd_self_apply]
    ring
  change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
    (prolateWMin_hasDenseDomain lam) (darbouxDualBasis lam hl i)
    (darbouxDualRaw lam hl j - ∑ k : Fin 4, c k j • L0_analyticBasis lam hl k) = 0
  rw [boundaryForm_sub_right, boundaryForm_sum_right]
  change ω (darbouxDualBasis lam hl i) (darbouxDualRaw lam hl j) -
    (∑ k : Fin 4, ω (darbouxDualBasis lam hl i)
      (c k j • L0_analyticBasis lam hl k)) = 0
  have h1 : ω (darbouxDualBasis lam hl i) (darbouxDualRaw lam hl j) =
      ω (darbouxDualRaw lam hl i) (darbouxDualRaw lam hl j) + c i j := by
    change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam)
      (darbouxDualRaw lam hl i - ∑ k : Fin 4, c k i • L0_analyticBasis lam hl k)
      (darbouxDualRaw lam hl j) = _
    rw [boundaryForm_sub_left, boundaryForm_sum_left]
    have hsum_k : (∑ k : Fin 4, ω (c k i • L0_analyticBasis lam hl k) (darbouxDualRaw lam hl j)) =
        starRingEnd ℂ (c j i) := by
      have hterm : ∀ k ∈ Finset.univ,
          ω (c k i • L0_analyticBasis lam hl k) (darbouxDualRaw lam hl j) =
          if k = j then starRingEnd ℂ (c j i) else 0 := by
        intro k _
        change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
          (prolateWMin_hasDenseDomain lam) (c k i • L0_analyticBasis lam hl k)
          (darbouxDualRaw lam hl j) = _
        rw [boundaryForm_smul_left, boundaryForm_L0_darbouxDualRaw lam hl k j]
        split_ifs with hkj
        · subst hkj; simp
        · simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ j]
      simp
    rw [hsum_k, hconj]
    ring
  have hsumL : (∑ k : Fin 4,
      ω (darbouxDualBasis lam hl i) (c k j • L0_analyticBasis lam hl k)) = -c i j := by
    have hterm : ∀ k ∈ Finset.univ,
        ω (darbouxDualBasis lam hl i) (c k j • L0_analyticBasis lam hl k) =
        if k = i then -c i j else 0 := by
      intro k _
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam) (darbouxDualBasis lam hl i)
        (c k j • L0_analyticBasis lam hl k) = _
      rw [boundaryForm_smul_right]
      have hdual' : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
          (prolateWMin_hasDenseDomain lam) (darbouxDualBasis lam hl i)
          (L0_analyticBasis lam hl k) = if i = k then -1 else 0 := by
        change ω (darbouxDualBasis lam hl i) (L0_analyticBasis lam hl k) = _
        exact hdual_L0 k
      rw [hdual']
      by_cases hki : k = i
      · subst hki; simp
      · simp [hki, Ne.symm hki]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Finset.univ i]
    simp
  rw [h1, hsumL]
  dsimp [c]
  ring

/-- Eight-element Darboux tuple `(e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇)` in
`BoundarySpace (prolateWMin lam)`, pairing `(2k, 2k+1)`. -/
def darbouxTuple (lam : ℝ) (hl : 0 < lam) : Fin 8 → BoundarySpace (prolateWMin lam)
  | 0 => L0_analyticBasis lam hl 0
  | 1 => darbouxDualBasis lam hl 0
  | 2 => L0_analyticBasis lam hl 1
  | 3 => darbouxDualBasis lam hl 1
  | 4 => L0_analyticBasis lam hl 2
  | 5 => darbouxDualBasis lam hl 2
  | 6 => L0_analyticBasis lam hl 3
  | 7 => darbouxDualBasis lam hl 3

private theorem boundaryForm_darbouxTuple (lam : ℝ) (hl : 0 < lam) (i j : Fin 8) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (darbouxTuple lam hl i) (darbouxTuple lam hl j) =
    prolateSesquiOmega (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
  have hL0 : ∀ a b : Fin 4,
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (L0_analyticBasis lam hl a) (L0_analyticBasis lam hl b) = 0 := fun a b =>
    boundaryForm_eq_zero_of_mem_L0 (hl := hl)
      (by fin_cases a <;> exact Submodule.subset_span (by simp [L0_analyticBasis]))
      (by fin_cases b <;> exact Submodule.subset_span (by simp [L0_analyticBasis]))
  have hLD := boundaryForm_L0_darbouxDual lam hl
  have hDD := boundaryForm_darbouxDual_self lam hl
  have hDL : ∀ a b : Fin 4,
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (darbouxDualBasis lam hl a) (L0_analyticBasis lam hl b) =
      if a = b then -1 else 0 := fun a b => by
    rw [boundaryForm_skewHermitian, hLD b a]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  fin_cases i <;> fin_cases j <;>
    simp [darbouxTuple, prolateSesquiOmega, hL0, hLD, hDD, hDL]

theorem darbouxTuple_linearIndependent (lam : ℝ) (hl : 0 < lam) :
    LinearIndependent ℂ (darbouxTuple lam hl) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hpartner : ∀ p : Fin 8,
      (∑ j : Fin 8, c j * prolateSesquiOmega (Pi.single p (1 : ℂ)) (Pi.single j (1 : ℂ))) = 0 := by
    intro p
    have hz : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam) (darbouxTuple lam hl p)
        (∑ j : Fin 8, c j • darbouxTuple lam hl j) = 0 := by
      rw [hc]
      have h0 : (0 : BoundarySpace (prolateWMin lam)) =
          (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
      rw [h0, boundaryForm_smul_right, zero_mul]
    have hsum : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam) (darbouxTuple lam hl p)
        (∑ j : Fin 8, c j • darbouxTuple lam hl j) =
        ∑ j : Fin 8, c j * prolateSesquiOmega (Pi.single p (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
      have hlin : ∀ (s : Finset (Fin 8)),
          boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
            (prolateWMin_hasDenseDomain lam) (darbouxTuple lam hl p)
            (∑ j ∈ s, c j • darbouxTuple lam hl j) =
          ∑ j ∈ s, c j * boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
            (prolateWMin_hasDenseDomain lam) (darbouxTuple lam hl p) (darbouxTuple lam hl j) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          simp only [Finset.sum_empty]
          have h0 : (0 : BoundarySpace (prolateWMin lam)) =
              (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
          rw [h0, boundaryForm_smul_right, zero_mul]
        | @insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_right,
            boundaryForm_smul_right, ih]
      rw [hlin Finset.univ]
      exact Finset.sum_congr rfl fun j _ => by rw [boundaryForm_darbouxTuple lam hl p j]
    exact hsum.symm.trans hz
  fin_cases i
  · have h := hpartner 1; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 0; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 3; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 2; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 5; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 4; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 7; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h
  · have h := hpartner 6; simp [Fin.sum_univ_eight, prolateSesquiOmega] at h; exact h

/-- Unconditional Darboux basis of `BoundarySpace (prolateWMin lam)`. -/
def prolateDarbouxBasis (lam : ℝ) (hl : 0 < lam) :
    Module.Basis (Fin 8) ℂ (BoundarySpace (prolateWMin lam)) :=
  Module.Basis.mk (darbouxTuple_linearIndependent lam hl) (by
    have ⟨_, _, hBdyFin, _, _, hBdy8⟩ := prolate_deficiency_dimensions lam hl
    have _ := hBdyFin
    have hfin : Module.finrank ℂ (Submodule.span ℂ (Set.range (darbouxTuple lam hl))) = 8 := by
      rw [finrank_span_eq_card (darbouxTuple_linearIndependent lam hl), Fintype.card_fin]
    have htop : Submodule.span ℂ (Set.range (darbouxTuple lam hl)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (hfin.trans hBdy8.symm)
    rw [htop])

/-- Unconditional `ℂ`-linear Darboux isomorphism `BoundarySpace (prolateWMin lam) ≃ₗ[ℂ] (Fin 8 → ℂ)`. -/
def prolateDarbouxEquiv (lam : ℝ) (hl : 0 < lam) :
    BoundarySpace (prolateWMin lam) ≃ₗ[ℂ] (Fin 8 → ℂ) :=
  (prolateDarbouxBasis lam hl).equivFun

theorem prolateDarbouxEquiv_tuple (lam : ℝ) (hl : 0 < lam) (i : Fin 8) :
    prolateDarbouxEquiv lam hl (darbouxTuple lam hl i) = Pi.single i (1 : ℂ) := by
  let b := prolateDarbouxBasis lam hl
  have hcoe : prolateDarbouxBasis lam hl i = darbouxTuple lam hl i := by
    simp [prolateDarbouxBasis]
  ext j
  change b.equivFun (darbouxTuple lam hl i) j = _
  rw [← hcoe]
  rw [b.equivFun_self]
  simp [Pi.single_apply, eq_comm]

theorem prolateDarbouxEquiv_symm_single (lam : ℝ) (hl : 0 < lam) (i : Fin 8) :
    (prolateDarbouxEquiv lam hl).symm (Pi.single i (1 : ℂ)) = darbouxTuple lam hl i := by
  rw [← prolateDarbouxEquiv_tuple lam hl i, LinearEquiv.symm_apply_apply]

theorem prolateDarbouxEquiv_intertwines (lam : ℝ) (hl : 0 < lam)
    (u v : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      u v =
    prolateSesquiOmega (prolateDarbouxEquiv lam hl u) (prolateDarbouxEquiv lam hl v) := by
  let e := prolateDarbouxEquiv lam hl
  let b := prolateDarbouxBasis lam hl
  have hbval : ∀ i : Fin 8, b i = darbouxTuple lam hl i := by
    intro i
    simp [b, prolateDarbouxBasis]
  have hu : u = ∑ i : Fin 8, e u i • darbouxTuple lam hl i := by
    calc u = ∑ i : Fin 8, b.equivFun u i • b i := (b.sum_equivFun u).symm
      _ = ∑ i : Fin 8, e u i • darbouxTuple lam hl i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hbval i]
        rfl
  have hv : v = ∑ j : Fin 8, e v j • darbouxTuple lam hl j := by
    calc v = ∑ j : Fin 8, b.equivFun v j • b j := (b.sum_equivFun v).symm
      _ = ∑ j : Fin 8, e v j • darbouxTuple lam hl j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← hbval j]
        rfl
  have hlin_l : ∀ (s : Finset (Fin 8)) (w : BoundarySpace (prolateWMin lam)),
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (∑ i ∈ s, e u i • darbouxTuple lam hl i) w =
      ∑ i ∈ s, starRingEnd ℂ (e u i) *
        boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
          (darbouxTuple lam hl i) w := by
    intro s w
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : BoundarySpace (prolateWMin lam)) =
          (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
      rw [h0, boundaryForm_smul_left, _root_.map_zero, zero_mul]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_left,
        boundaryForm_smul_left, ih]
  have hlin_r : ∀ (i : Fin 8) (s : Finset (Fin 8)),
      boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
        (darbouxTuple lam hl i) (∑ j ∈ s, e v j • darbouxTuple lam hl j) =
      ∑ j ∈ s, e v j *
        boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
          (darbouxTuple lam hl i) (darbouxTuple lam hl j) := by
    intro i s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      have h0 : (0 : BoundarySpace (prolateWMin lam)) =
          (0 : ℂ) • (0 : BoundarySpace (prolateWMin lam)) := by simp
      rw [h0, boundaryForm_smul_right, zero_mul]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, boundaryForm_add_right,
        boundaryForm_smul_right, ih]
  conv_lhs => rw [hu, hv]
  rw [hlin_l Finset.univ]
  simp_rw [hlin_r _ Finset.univ, boundaryForm_darbouxTuple lam hl]
  simp only [Fin.sum_univ_eight, prolateSesquiOmega, Pi.single_apply, Fin.isValue]
  norm_num
  ring

theorem comap_L0_prolate_eq_L0_analytic (lam : ℝ) (hl : 0 < lam) :
    L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap = L0_analytic lam hl := by
  have ⟨_, _, hBdyFin, _, _, _⟩ := prolate_deficiency_dimensions lam hl
  have _ := hBdyFin
  have hle : L0_analytic lam hl ≤ L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap := by
    have hspan : Submodule.span ℂ (Set.range (L0_analyticBasis lam hl)) = L0_analytic lam hl := by
      have hrange : Set.range (L0_analyticBasis lam hl) =
          {boundaryQuot (prolateWMin lam) (betaPlusWMinDom lam hl),
           boundaryQuot (prolateWMin lam) (betaPlusHatWMinDom lam hl),
           boundaryQuot (prolateWMin lam) (betaMinusWMinDom lam hl),
           boundaryQuot (prolateWMin lam) (betaMinusHatWMinDom lam hl)} := by
        ext v
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [L0_analyticBasis]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by simp [L0_analyticBasis]⟩
          · exact ⟨1, by simp [L0_analyticBasis]⟩
          · exact ⟨2, by simp [L0_analyticBasis]⟩
          · exact ⟨3, by simp [L0_analyticBasis]⟩
      rw [hrange]; rfl
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe]
    fin_cases i
    · change prolateDarbouxEquiv lam hl (darbouxTuple lam hl 0) ∈ L0_prolate
      rw [prolateDarbouxEquiv_tuple, mem_L0_iff]; simp
    · change prolateDarbouxEquiv lam hl (darbouxTuple lam hl 2) ∈ L0_prolate
      rw [prolateDarbouxEquiv_tuple, mem_L0_iff]; simp
    · change prolateDarbouxEquiv lam hl (darbouxTuple lam hl 4) ∈ L0_prolate
      rw [prolateDarbouxEquiv_tuple, mem_L0_iff]; simp
    · change prolateDarbouxEquiv lam hl (darbouxTuple lam hl 6) ∈ L0_prolate
      rw [prolateDarbouxEquiv_tuple, mem_L0_iff]; simp
  have hfin : Module.finrank ℂ (L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap) =
      Module.finrank ℂ (L0_analytic lam hl) := by
    have hmap : (L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap).map
        (prolateDarbouxEquiv lam hl).toLinearMap = L0_prolate := by
      ext y
      simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy; exact ⟨(prolateDarbouxEquiv lam hl).symm y, by simp [hy], by simp⟩
    have h1 := ((prolateDarbouxEquiv lam hl).submoduleMap
      (L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap)).finrank_eq
    change Module.finrank ℂ (L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap) =
      Module.finrank ℂ ((L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap).map
        (prolateDarbouxEquiv lam hl).toLinearMap) at h1
    rw [hmap, L0_finrank] at h1
    rw [L0_analytic_finrank lam hl]
    exact h1
  exact (Submodule.eq_of_le_of_finrank_le hle hfin.le).symm

/-- Log-flux vanishing characterization on `BoundarySpace (prolateWMin lam)`: `ξ ∈ dom(W_sa)`
iff the four odd Darboux log-flux coordinates vanish. -/
theorem mem_W_sa_domain_iff_logFlux_zero (lam : ℝ) (hl : 0 < lam) (ξ : L²) :
    ξ ∈ (W_sa lam hl).domain ↔
      ∃ hξ : ξ ∈ (prolateWMin lam)†.domain,
        logFluxMap (prolateDarbouxEquiv lam hl (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)) = 0 := by
  change ξ ∈ (boundaryExtension (prolateWMin lam) (L0_analytic lam hl)).domain ↔ _
  rw [mem_boundaryExtension_domain_iff]
  constructor
  · rintro ⟨hξ, hL⟩
    refine ⟨hξ, ?_⟩
    have hcoords : prolateDarbouxEquiv lam hl
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) ∈ L0_prolate := by
      have hcomap : boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩ ∈
          L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap := by
        rw [comap_L0_prolate_eq_L0_analytic lam hl]
        exact hL
      exact (Submodule.mem_comap.mp hcomap)
    rw [mem_L0_iff] at hcoords
    rcases hcoords with ⟨h1, h3, h5, h7⟩
    change (prolateDarbouxEquiv lam hl
      (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)) 1 = 0 at h1
    change (prolateDarbouxEquiv lam hl
      (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)) 3 = 0 at h3
    change (prolateDarbouxEquiv lam hl
      (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)) 5 = 0 at h5
    change (prolateDarbouxEquiv lam hl
      (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩)) 7 = 0 at h7
    ext i
    fin_cases i <;> simp [logFluxMap] <;> assumption
  · rintro ⟨hξ, hzero⟩
    refine ⟨hξ, ?_⟩
    have hcoords : prolateDarbouxEquiv lam hl
        (boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩) ∈ L0_prolate := by
      rw [mem_L0_iff]
      have h0 := congrFun hzero 0
      have h1 := congrFun hzero 1
      have h2 := congrFun hzero 2
      have h3 := congrFun hzero 3
      simpa [logFluxMap] using And.intro h0 (And.intro h1 (And.intro h2 h3))
    have hcomap : boundaryQuot (prolateWMin lam) ⟨ξ, hξ⟩ ∈
        L0_prolate.comap (prolateDarbouxEquiv lam hl).toLinearMap :=
      Submodule.mem_comap.mpr hcoords
    rw [comap_L0_prolate_eq_L0_analytic lam hl] at hcomap
    exact hcomap

/-- Conjugate a `ℂ`-linear endomorphism of `Fin 8 → ℂ` onto `BoundarySpace (prolateWMin lam)`. -/
def onBoundarySpace {lam : ℝ} (hl : 0 < lam) (M : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ)) :
    BoundarySpace (prolateWMin lam) →ₗ[ℂ] BoundarySpace (prolateWMin lam) :=
  (prolateDarbouxEquiv lam hl).symm.toLinearMap ∘ₗ M ∘ₗ (prolateDarbouxEquiv lam hl).toLinearMap

def P_boundary (lam : ℝ) (hl : 0 < lam) := onBoundarySpace hl P_proj
def Q_boundary (lam : ℝ) (hl : 0 < lam) := onBoundarySpace hl Q_proj
def J_boundary (lam : ℝ) (hl : 0 < lam) := onBoundarySpace hl J_darboux
def blockB_boundary (lam : ℝ) (hl : 0 < lam) := onBoundarySpace hl blockB
def blockC_boundary (lam : ℝ) (hl : 0 < lam) := onBoundarySpace hl blockC

private theorem onBoundarySpace_add {lam : ℝ} (hl : 0 < lam)
    (M N : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ)) :
    onBoundarySpace hl (M + N) = onBoundarySpace hl M + onBoundarySpace hl N := by
  ext x
  simp only [onBoundarySpace, LinearMap.comp_apply]
  exact (prolateDarbouxEquiv lam hl).symm.map_add _ _

private theorem onBoundarySpace_comp {lam : ℝ} (hl : 0 < lam)
    (M₁ M₂ : (Fin 8 → ℂ) →ₗ[ℂ] (Fin 8 → ℂ)) :
    onBoundarySpace hl M₁ ∘ₗ onBoundarySpace hl M₂ = onBoundarySpace hl (M₁ ∘ₗ M₂) := by
  ext x
  simp [onBoundarySpace]

theorem P_boundary_idem (lam : ℝ) (hl : 0 < lam) :
    P_boundary lam hl ∘ₗ P_boundary lam hl = P_boundary lam hl := by
  dsimp only [P_boundary]; rw [onBoundarySpace_comp, P_proj_idem]

theorem Q_boundary_idem (lam : ℝ) (hl : 0 < lam) :
    Q_boundary lam hl ∘ₗ Q_boundary lam hl = Q_boundary lam hl := by
  dsimp only [Q_boundary]; rw [onBoundarySpace_comp, Q_proj_idem]

theorem P_boundary_add_Q_boundary (lam : ℝ) (hl : 0 < lam) :
    P_boundary lam hl + Q_boundary lam hl = LinearMap.id := by
  ext x
  simp [P_boundary, Q_boundary, onBoundarySpace, Q_proj]

theorem range_P_boundary_eq_L0 (lam : ℝ) (hl : 0 < lam) :
    LinearMap.range (P_boundary lam hl) = L0_analytic lam hl := by
  rw [← comap_L0_prolate_eq_L0_analytic lam hl]
  ext v
  simp only [LinearMap.mem_range, P_boundary, onBoundarySpace, LinearMap.comp_apply,
    LinearEquiv.coe_coe, Submodule.mem_comap]
  constructor
  · rintro ⟨w, rfl⟩
    rw [LinearEquiv.apply_symm_apply]
    exact range_P_eq_L0 ▸ LinearMap.mem_range.mpr ⟨_, rfl⟩
  · intro hv
    have hv' : prolateDarbouxEquiv lam hl v ∈ LinearMap.range P_proj := by
      rwa [range_P_eq_L0]
    rcases hv' with ⟨y, hy⟩
    refine ⟨(prolateDarbouxEquiv lam hl).symm y, ?_⟩
    simp [hy]

theorem J_boundary_eq_blockB_add_blockC (lam : ℝ) (hl : 0 < lam) :
    J_boundary lam hl = blockB_boundary lam hl + blockC_boundary lam hl := by
  dsimp only [J_boundary, blockB_boundary, blockC_boundary]
  rw [← onBoundarySpace_add (lam := lam) hl blockB blockC, J_eq_blockB_add_blockC]

theorem anticommutator_BC_boundary (lam : ℝ) (hl : 0 < lam) :
    blockB_boundary lam hl ∘ₗ blockC_boundary lam hl +
      blockC_boundary lam hl ∘ₗ blockB_boundary lam hl = -LinearMap.id := by
  dsimp only [blockB_boundary, blockC_boundary]
  rw [onBoundarySpace_comp, onBoundarySpace_comp,
    ← onBoundarySpace_add (lam := lam) hl, anticommutator_BC]
  ext x
  simp [onBoundarySpace]

/-! ## 3. Forward invariance and commutation of `W_sa` under `𝓕`, parity, `P_λ`, and `P̂_λ` -/

theorem fourier_mem_W_sa {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    𝓕 ξ ∈ (W_sa lam hl).domain := by
  rw [mem_W_sa_domain_iff_lagrangeGreen_zero] at hξ ⊢
  rcases hξ with ⟨hmax, hbp, hbph, hbm, hbmh⟩
  refine ⟨fourier_mem_prolateWMax lam hmax, ?_, ?_, ?_, ?_⟩
  · have h := lagrangeGreen_fourier lam (betaPlusHatWMinDom lam hl) ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩
    have hFF : (⟨𝓕 (betaPlusHatWMinDom lam hl : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaPlusHatWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
        betaPlusWMinDom lam hl := by
      apply Subtype.ext
      change 𝓕 (betaPlusHatL2 lam) = betaPlusL2 lam
      rw [betaPlusHatL2, fourier_fourier_eq_reflect, betaPlusL2_even]
    rw [hFF] at h
    exact h.trans hbph
  · exact (lagrangeGreen_fourier lam (betaPlusWMinDom lam hl)
      ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩).trans hbp
  · have h := lagrangeGreen_fourier lam (betaMinusHatWMinDom lam hl) ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩
    have hFF : (⟨𝓕 (betaMinusHatWMinDom lam hl : L²),
        mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam
          (mem_wmax_of_wminAdjoint (betaMinusHatWMinDom lam hl).2))⟩ : (prolateWMin lam)†.domain) =
        -(betaMinusWMinDom lam hl) := by
      apply Subtype.ext
      change 𝓕 (betaMinusHatL2 lam) = -betaMinusL2 lam
      rw [betaMinusHatL2, fourier_fourier_eq_reflect, betaMinusL2_odd]
    rw [hFF, show -(betaMinusWMinDom lam hl) = (-1 : ℂ) • betaMinusWMinDom lam hl by simp,
      lagrangeGreen_smul_left, _root_.map_neg, map_one, neg_one_mul] at h
    exact neg_eq_zero.mp (h.trans hbmh)
  · exact (lagrangeGreen_fourier lam (betaMinusWMinDom lam hl)
      ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩).trans hbm

theorem W_sa_fourier {lam : ℝ} {hl : 0 < lam} (ξ : (W_sa lam hl).domain) :
    W_sa lam hl ⟨𝓕 (ξ : L²), fourier_mem_W_sa ξ.2⟩ = 𝓕 (W_sa lam hl ξ) := by
  have hmax : (ξ : L²) ∈ (prolateWMax lam).domain := (W_sa_le_W_max lam hl).1 ξ.2
  have hFmax : 𝓕 (ξ : L²) ∈ (prolateWMax lam).domain := fourier_mem_prolateWMax lam hmax
  have h1 : W_sa lam hl ⟨𝓕 (ξ : L²), fourier_mem_W_sa ξ.2⟩ = prolateWMax lam ⟨𝓕 (ξ : L²), hFmax⟩ :=
    @(W_sa_le_W_max lam hl).2 ⟨𝓕 (ξ : L²), fourier_mem_W_sa ξ.2⟩ ⟨𝓕 (ξ : L²), hFmax⟩ rfl
  have h2 : W_sa lam hl ξ = prolateWMax lam ⟨(ξ : L²), hmax⟩ :=
    @(W_sa_le_W_max lam hl).2 ξ ⟨(ξ : L²), hmax⟩ rfl
  rw [h1, h2, prolateWMax_fourier lam ⟨(ξ : L²), hmax⟩]

theorem reflectL2_mem_W_sa {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    reflectL2 ξ ∈ (W_sa lam hl).domain := by
  rw [← fourier_fourier_eq_reflect]
  exact fourier_mem_W_sa (fourier_mem_W_sa hξ)

theorem W_sa_reflect {lam : ℝ} {hl : 0 < lam} (ξ : (W_sa lam hl).domain) :
    W_sa lam hl ⟨reflectL2 (ξ : L²), reflectL2_mem_W_sa ξ.2⟩ = reflectL2 (W_sa lam hl ξ) := by
  have hFF : (⟨reflectL2 (ξ : L²), reflectL2_mem_W_sa ξ.2⟩ : (W_sa lam hl).domain) =
      ⟨𝓕 (𝓕 (ξ : L²)), fourier_mem_W_sa (fourier_mem_W_sa ξ.2)⟩ :=
    Subtype.ext (fourier_fourier_eq_reflect (ξ : L²)).symm
  rw [hFF, W_sa_fourier ⟨𝓕 (ξ : L²), fourier_mem_W_sa ξ.2⟩, W_sa_fourier ξ,
    fourier_fourier_eq_reflect]

/-! ### Parity splitting of `BoundarySpace (prolateWMin lam) = boundaryEven ⊕ boundaryOdd` -/

private def fourierBoundaryDom (lam : ℝ) :
    (prolateWMin lam)†.domain →ₗ[ℂ] (prolateWMin lam)†.domain where
  toFun x := ⟨𝓕 (x : L²), mem_wminAdjoint_of_wmax (fourier_mem_prolateWMax lam (mem_wmax_of_wminAdjoint x.2))⟩
  map_add' x y := Subtype.ext ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_add x y)
  map_smul' c x := Subtype.ext ((MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_smul c x)

/-- Fourier involution on `BoundarySpace (prolateWMin lam)`. -/
def fourierBoundary (lam : ℝ) :
    BoundarySpace (prolateWMin lam) →ₗ[ℂ] BoundarySpace (prolateWMin lam) :=
  Submodule.mapQ (domInAdjoint (prolateWMin lam)) (domInAdjoint (prolateWMin lam))
    (fourierBoundaryDom lam) (by
      intro x hx
      change (fourierBoundaryDom lam x : (prolateWMin lam)†.domain) ∈
        domInAdjoint (prolateWMin lam)
      rw [mem_domInAdjoint_iff]
      exact fourier_mem_prolateWMin lam hx)

theorem fourierBoundary_mk (lam : ℝ) (x : (prolateWMin lam)†.domain) :
    fourierBoundary lam (boundaryQuot (prolateWMin lam) x) =
      boundaryQuot (prolateWMin lam) (fourierBoundaryDom lam x) :=
  rfl

theorem fourierBoundary_symplectic (lam : ℝ)
    (u v : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (fourierBoundary lam u) (fourierBoundary lam v) =
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      u v := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v using Submodule.Quotient.induction_on with
    | _ y =>
      change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
        (prolateWMin_hasDenseDomain lam)
        (fourierBoundary lam (boundaryQuot (prolateWMin lam) x))
        (fourierBoundary lam (boundaryQuot (prolateWMin lam) y)) = _
      rw [fourierBoundary_mk, fourierBoundary_mk, boundaryForm_mk]
      exact lagrangeGreen_fourier lam x y

/-- Parity reflection `x ↦ -x` on `BoundarySpace (prolateWMin lam)`. -/
def reflectBoundary (lam : ℝ) :
    BoundarySpace (prolateWMin lam) →ₗ[ℂ] BoundarySpace (prolateWMin lam) :=
  fourierBoundary lam ∘ₗ fourierBoundary lam

private theorem reflectL2_involutive (u : L²) : reflectL2 (reflectL2 u) = u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (reflectL2 u),
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (reflectL2_coeFn u)] with x h1 h2
  have h2' : (reflectL2 u : ℝ → ℂ) (-x) = u (- -x) := h2
  rw [h1, h2', neg_neg]

theorem reflectBoundary_involutive (lam : ℝ) :
    reflectBoundary lam ∘ₗ reflectBoundary lam = LinearMap.id := by
  ext u
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    change fourierBoundary lam (fourierBoundary lam
      (fourierBoundary lam (fourierBoundary lam (boundaryQuot (prolateWMin lam) x)))) =
        boundaryQuot (prolateWMin lam) x
    rw [fourierBoundary_mk, fourierBoundary_mk, fourierBoundary_mk, fourierBoundary_mk]
    congr 1
    apply Subtype.ext
    change 𝓕 (𝓕 (𝓕 (𝓕 (x : L²)))) = (x : L²)
    rw [fourier_fourier_eq_reflect, fourier_fourier_eq_reflect, reflectL2_involutive]

theorem reflectBoundary_symplectic (lam : ℝ)
    (u v : BoundarySpace (prolateWMin lam)) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      (reflectBoundary lam u) (reflectBoundary lam v) =
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      u v := by
  change boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
    (prolateWMin_hasDenseDomain lam)
    (fourierBoundary lam (fourierBoundary lam u))
    (fourierBoundary lam (fourierBoundary lam v)) = _
  rw [fourierBoundary_symplectic, fourierBoundary_symplectic]

def boundaryEven (lam : ℝ) : Submodule ℂ (BoundarySpace (prolateWMin lam)) :=
  LinearMap.ker (reflectBoundary lam - LinearMap.id)

def boundaryOdd (lam : ℝ) : Submodule ℂ (BoundarySpace (prolateWMin lam)) :=
  LinearMap.ker (reflectBoundary lam + LinearMap.id)

theorem mem_boundaryEven_iff {lam : ℝ} {u : BoundarySpace (prolateWMin lam)} :
    u ∈ boundaryEven lam ↔ reflectBoundary lam u = u := by
  rw [boundaryEven, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

theorem mem_boundaryOdd_iff {lam : ℝ} {u : BoundarySpace (prolateWMin lam)} :
    u ∈ boundaryOdd lam ↔ reflectBoundary lam u = -u := by
  rw [boundaryOdd, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg]

private theorem dualYPlus_reflection_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (yPlusL2 lam hl) = yPlusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (yPlusL2 lam hl),
    (yPlus_memLp lam hl).coeFn_toLp,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      ((yPlus_memLp lam hl).coeFn_toLp)] with x hreflect hself hneg
  change (yPlusL2 lam hl : ℝ → ℂ) x = yPlusFun lam x at hself
  have hneg' : (yPlusL2 lam hl : ℝ → ℂ) (-x) = yPlusFun lam (-x) := hneg
  rw [hreflect, hself, hneg']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [yPlusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx, yPlusCore, yPlusCore]
    simp
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := by
      intro h
      exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [yPlusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]

private theorem dualYMinus_reflection_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (yMinusL2 lam hl) = -yMinusL2 lam hl := by
  apply MeasureTheory.Lp.ext
  filter_upwards [reflectL2_coeFn (yMinusL2 lam hl),
    MeasureTheory.Lp.coeFn_neg (yMinusL2 lam hl),
    (yMinus_memLp lam hl).coeFn_toLp,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      ((yMinus_memLp lam hl).coeFn_toLp)] with x hreflect hneg hself hflip
  change (yMinusL2 lam hl : ℝ → ℂ) x = yMinusFun lam x at hself
  have hflip' : (yMinusL2 lam hl : ℝ → ℂ) (-x) = yMinusFun lam (-x) := hflip
  rw [hreflect, hneg, Pi.neg_apply, hself, hflip']
  by_cases hx : x ∈ Set.Icc (-(2 * lam)) (2 * lam)
  · have hnx : -x ∈ Set.Icc (-(2 * lam)) (2 * lam) :=
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp only [yMinusFun]
    rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx, yMinusCore, yMinusCore,
      yPlusCore, yPlusCore]
    push_cast
    simp
  · have hnx : -x ∉ Set.Icc (-(2 * lam)) (2 * lam) := by
      intro h
      exact hx ⟨by linarith [h.2], by linarith [h.1]⟩
    dsimp only [yMinusFun]
    rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx, neg_zero]

private theorem dualYPlusHat_reflection_even (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (yPlusL2 lam hl)) = 𝓕 (yPlusL2 lam hl) := by
  rw [reflect_fourier_comm, dualYPlus_reflection_even]

private theorem dualYMinusHat_reflection_odd (lam : ℝ) (hl : 0 < lam) :
    reflectL2 (𝓕 (yMinusL2 lam hl)) = -𝓕 (yMinusL2 lam hl) := by
  rw [reflect_fourier_comm, dualYMinus_reflection_odd]
  exact (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).map_neg (yMinusL2 lam hl)

theorem isCompl_boundaryEven_odd (lam : ℝ) :
    IsCompl (boundaryEven lam) (boundaryOdd lam) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext u
    simp only [Submodule.mem_inf, mem_boundaryEven_iff, mem_boundaryOdd_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨he, ho⟩
      have h2 : (2 : ℂ) • u = 0 := by
        have : u + u = 0 := by
          calc u + u = reflectBoundary lam u + u := by rw [he]
            _ = -u + u := by rw [ho]
            _ = 0 := neg_add_cancel _
        simpa [two_smul] using this
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    · rintro rfl; simp
  · rw [codisjoint_iff, eq_top_iff]
    intro u _
    have hsplit : u = ((1 / 2 : ℂ) • (u + reflectBoundary lam u)) +
        ((1 / 2 : ℂ) • (u - reflectBoundary lam u)) := by
      rw [smul_add, smul_sub]
      have hu : (1 / 2 : ℂ) • u + (1 / 2 : ℂ) • u = u := by
        rw [← add_smul]
        norm_num
      calc u = (1 / 2 : ℂ) • u + (1 / 2 : ℂ) • u := hu.symm
        _ = ((1 / 2 : ℂ) • u + (1 / 2 : ℂ) • reflectBoundary lam u) +
            ((1 / 2 : ℂ) • u - (1 / 2 : ℂ) • reflectBoundary lam u) := by abel
    have hrev : reflectBoundary lam (reflectBoundary lam u) = u := by
      simpa using LinearMap.congr_fun (reflectBoundary_involutive lam) u
    have he : (1 / 2 : ℂ) • (u + reflectBoundary lam u) ∈ boundaryEven lam := by
      rw [mem_boundaryEven_iff, _root_.map_smul, _root_.map_add, hrev, add_comm]
    have ho : (1 / 2 : ℂ) • (u - reflectBoundary lam u) ∈ boundaryOdd lam := by
      rw [mem_boundaryOdd_iff, _root_.map_smul, _root_.map_sub, hrev, ← smul_neg]
      congr 1
      abel
    rw [hsplit]
    exact Submodule.add_mem_sup he ho

theorem boundaryForm_even_odd_eq_zero {lam : ℝ}
    {u v : BoundarySpace (prolateWMin lam)}
    (hu : u ∈ boundaryEven lam) (hv : v ∈ boundaryOdd lam) :
    boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam) (prolateWMin_hasDenseDomain lam)
      u v = 0 := by
  have he : reflectBoundary lam u = u := mem_boundaryEven_iff.mp hu
  have ho : reflectBoundary lam v = -v := mem_boundaryOdd_iff.mp hv
  have hs := reflectBoundary_symplectic lam u v
  rw [he, ho, show -v = (-1 : ℂ) • v by simp, boundaryForm_smul_right, neg_one_mul] at hs
  have h2 : (2 : ℂ) * boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
      (prolateWMin_hasDenseDomain lam) u v = 0 := by
    linear_combination -hs
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem boundaryEven_odd_finrank (lam : ℝ) (hl : 0 < lam) :
    Module.finrank ℂ (boundaryEven lam) = 4 ∧
    Module.finrank ℂ (boundaryOdd lam) = 4 := by
  have ⟨_, _, hBdyFin, _, _, hBdy8⟩ := prolate_deficiency_dimensions lam hl
  have _ := hBdyFin
  have hsum : Module.finrank ℂ (boundaryEven lam) + Module.finrank ℂ (boundaryOdd lam) = 8 := by
    rw [Submodule.finrank_add_eq_of_isCompl (isCompl_boundaryEven_odd lam), hBdy8]
  have hL0_mem : ∀ i : Fin 4,
      (if i.1 < 2 then L0_analyticBasis lam hl i ∈ boundaryEven lam
        else L0_analyticBasis lam hl i ∈ boundaryOdd lam) := by
    intro i
    fin_cases i
    · rw [mem_boundaryEven_iff, L0_analyticBasis.eq_def, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      congr 1; apply Subtype.ext
      change 𝓕 (𝓕 (betaPlusL2 lam)) = betaPlusL2 lam
      rw [fourier_fourier_eq_reflect, betaPlusL2_even]
    · rw [mem_boundaryEven_iff, L0_analyticBasis.eq_def, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      congr 1; apply Subtype.ext
      change 𝓕 (𝓕 (betaPlusHatL2 lam)) = betaPlusHatL2 lam
      rw [fourier_fourier_eq_reflect, betaPlusHatL2_even]
    · rw [mem_boundaryOdd_iff, L0_analyticBasis.eq_def, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      have heq : 𝓕 (𝓕 (betaMinusL2 lam)) = -betaMinusL2 lam := by
        rw [fourier_fourier_eq_reflect, betaMinusL2_odd]
      have hdom : fourierBoundaryDom lam (fourierBoundaryDom lam
          (betaMinusWMinDom lam hl)) = -(betaMinusWMinDom lam hl) := by
        apply Subtype.ext
        exact heq
      rw [hdom]
      simp
    · rw [mem_boundaryOdd_iff, L0_analyticBasis.eq_def, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      have heq : 𝓕 (𝓕 (betaMinusHatL2 lam)) = -betaMinusHatL2 lam := by
        rw [fourier_fourier_eq_reflect, betaMinusHatL2_odd]
      have hdom : fourierBoundaryDom lam (fourierBoundaryDom lam
          (betaMinusHatWMinDom lam hl)) = -(betaMinusHatWMinDom lam hl) := by
        apply Subtype.ext
        exact heq
      rw [hdom]
      simp
  have hDualRaw_mem : ∀ i : Fin 4,
      (if i.1 < 2 then darbouxDualRaw lam hl i ∈ boundaryEven lam
        else darbouxDualRaw lam hl i ∈ boundaryOdd lam) := by
    intro i
    fin_cases i <;> simp only [Nat.reduceLT, ↓reduceIte, darbouxDualRaw]
    · rw [mem_boundaryEven_iff, L0_dualTest.eq_def, _root_.map_smul, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      congr 2; apply Subtype.ext
      change 𝓕 (𝓕 (yPlusL2 lam hl)) = yPlusL2 lam hl
      rw [fourier_fourier_eq_reflect, dualYPlus_reflection_even]
    · rw [mem_boundaryEven_iff, L0_dualTest.eq_def, _root_.map_smul, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk]
      congr 2; apply Subtype.ext
      change 𝓕 (𝓕 (𝓕 (yPlusL2 lam hl))) = 𝓕 (yPlusL2 lam hl)
      rw [fourier_fourier_eq_reflect, reflect_fourier_comm, dualYPlus_reflection_even]
    · rw [mem_boundaryOdd_iff, L0_dualTest.eq_def, _root_.map_smul, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk, ← smul_neg]
      congr 2
      have heq : 𝓕 (𝓕 (yMinusL2 lam hl)) = -yMinusL2 lam hl := by
        rw [fourier_fourier_eq_reflect, dualYMinus_reflection_odd]
      have hdom : fourierBoundaryDom lam (fourierBoundaryDom lam
          (yMinusWMinDom lam hl)) = -(yMinusWMinDom lam hl) := by
        apply Subtype.ext
        exact heq
      rw [hdom]
      simp
    · rw [mem_boundaryOdd_iff, L0_dualTest.eq_def, _root_.map_smul, reflectBoundary, LinearMap.comp_apply,
        fourierBoundary_mk, fourierBoundary_mk, ← smul_neg]
      congr 2
      have heq : 𝓕 (𝓕 (𝓕 (yMinusL2 lam hl))) = -𝓕 (yMinusL2 lam hl) := by
        rw [fourier_fourier_eq_reflect]
        calc
          reflectL2 (𝓕 (yMinusL2 lam hl)) = 𝓕 (reflectL2 (yMinusL2 lam hl)) :=
            reflect_fourier_comm _
          _ = 𝓕 (-yMinusL2 lam hl) := by
            exact congrArg 𝓕 (dualYMinus_reflection_odd lam hl)
          _ = -𝓕 (yMinusL2 lam hl) := by simp
      have hdom : fourierBoundaryDom lam (fourierBoundaryDom lam
          (yMinusHatWMinDom lam hl)) = -(yMinusHatWMinDom lam hl) := by
        apply Subtype.ext
        exact heq
      rw [hdom]
      simp
  have hEven4 : 4 ≤ Module.finrank ℂ (boundaryEven lam) := by
    let fE : Fin 4 → BoundarySpace (prolateWMin lam) := fun k => darbouxTuple lam hl ⟨k.1, by omega⟩
    have hfE_li : LinearIndependent ℂ fE :=
      (darbouxTuple_linearIndependent lam hl).comp (fun k : Fin 4 => (⟨k.1, by omega⟩ : Fin 8))
        (fun a b h => Fin.ext (Fin.mk.inj h))
    have hfE_mem : ∀ k : Fin 4, fE k ∈ boundaryEven lam := by
      intro k
      fin_cases k
      · exact hL0_mem 0
      · dsimp [fE, darbouxTuple, darbouxDualBasis]
        refine Submodule.sub_mem _ (hDualRaw_mem 0) (Submodule.sum_mem _ fun m _ => ?_)
        by_cases hm : m.1 < 2
        · exact Submodule.smul_mem _ _ (by simpa [hm] using hL0_mem m)
        · have h0 : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
              (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl m) (darbouxDualRaw lam hl 0) = 0 := by
            rw [boundaryForm_skewHermitian,
              boundaryForm_even_odd_eq_zero (by simpa using hDualRaw_mem 0) (by simpa [hm] using hDualRaw_mem m),
              _root_.map_zero, neg_zero]
          simp [h0]
      · exact hL0_mem 1
      · dsimp [fE, darbouxTuple, darbouxDualBasis]
        refine Submodule.sub_mem _ (hDualRaw_mem 1) (Submodule.sum_mem _ fun m _ => ?_)
        by_cases hm : m.1 < 2
        · exact Submodule.smul_mem _ _ (by simpa [hm] using hL0_mem m)
        · have h0 : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
              (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl m) (darbouxDualRaw lam hl 1) = 0 := by
            rw [boundaryForm_skewHermitian,
              boundaryForm_even_odd_eq_zero (by simpa using hDualRaw_mem 1) (by simpa [hm] using hDualRaw_mem m),
              _root_.map_zero, neg_zero]
          simp [h0]
    have hle : Submodule.span ℂ (Set.range fE) ≤ boundaryEven lam := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hfE_mem k
    have hfin := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hfE_li, Fintype.card_fin] at hfin
  have hOdd4 : 4 ≤ Module.finrank ℂ (boundaryOdd lam) := by
    let fO : Fin 4 → BoundarySpace (prolateWMin lam) := fun k => darbouxTuple lam hl ⟨k.1 + 4, by omega⟩
    have hfO_li : LinearIndependent ℂ fO :=
      (darbouxTuple_linearIndependent lam hl).comp (fun k : Fin 4 => (⟨k.1 + 4, by omega⟩ : Fin 8))
        (fun a b h => Fin.ext (by have := Fin.mk.inj h; omega))
    have hfO_mem : ∀ k : Fin 4, fO k ∈ boundaryOdd lam := by
      intro k
      fin_cases k
      · exact hL0_mem 2
      · dsimp [fO, darbouxTuple, darbouxDualBasis]
        refine Submodule.sub_mem _ (hDualRaw_mem 2) (Submodule.sum_mem _ fun m _ => ?_)
        by_cases hm : m.1 < 2
        · have h0 : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
              (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl m) (darbouxDualRaw lam hl 2) = 0 :=
            boundaryForm_even_odd_eq_zero (by simpa [hm] using hDualRaw_mem m) (by simpa using hDualRaw_mem 2)
          simp [h0]
        · exact Submodule.smul_mem _ _ (by simpa [hm] using hL0_mem m)
      · exact hL0_mem 3
      · dsimp [fO, darbouxTuple, darbouxDualBasis]
        refine Submodule.sub_mem _ (hDualRaw_mem 3) (Submodule.sum_mem _ fun m _ => ?_)
        by_cases hm : m.1 < 2
        · have h0 : boundaryForm (prolateWMin lam) (prolateWMin_isSymmetric lam)
              (prolateWMin_hasDenseDomain lam) (darbouxDualRaw lam hl m) (darbouxDualRaw lam hl 3) = 0 :=
            boundaryForm_even_odd_eq_zero (by simpa [hm] using hDualRaw_mem m) (by simpa using hDualRaw_mem 3)
          simp [h0]
        · exact Submodule.smul_mem _ _ (by simpa [hm] using hL0_mem m)
    have hle : Submodule.span ℂ (Set.range fO) ≤ boundaryOdd lam := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hfO_mem k
    have hfin := Submodule.finrank_mono hle
    rwa [finrank_span_eq_card hfO_li, Fintype.card_fin] at hfin
  omega

/-! ### Time-limiting `P_λ` and band-limiting `P̂_λ` invariance & commutation on `W_sa` -/

private noncomputable def interiorCutoffFun (lam : ℝ) (_hl : 0 < lam) (n : ℕ) (x : ℝ) : ℂ :=
  let scale : ℝ := (n : ℝ) + (Nat.ceil (3 / lam) : ℝ)
  ((Real.smoothTransition (scale * (lam - x)) * Real.smoothTransition (scale * (lam + x)) : ℝ) : ℂ)

private theorem interiorCutoff_scale_ge {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    3 ≤ lam * ((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) := by
  have hc : 3 / lam ≤ (Nat.ceil (3 / lam) : ℝ) := Nat.le_ceil (3 / lam)
  have h1 : 3 ≤ lam * (Nat.ceil (3 / lam) : ℝ) := by
    calc 3 = lam * (3 / lam) := by field_simp [hl.ne']
      _ ≤ lam * (Nat.ceil (3 / lam) : ℝ) := mul_le_mul_of_nonneg_left hc hl.le
  have h2 : 0 ≤ lam * (n : ℝ) := mul_nonneg hl.le (Nat.cast_nonneg n)
  linarith

private theorem interiorCutoffFun_eq_zero_of_not_Ioo {lam : ℝ} (hl : 0 < lam) (n : ℕ) {x : ℝ}
    (hx : x ∉ Set.Ioo (-lam) lam) :
    interiorCutoffFun lam hl n x = 0 := by
  dsimp [interiorCutoffFun]
  have hscale : 0 < (n : ℝ) + (Nat.ceil (3 / lam) : ℝ) := by
    have := interiorCutoff_scale_ge hl n
    nlinarith [hl]
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hx
  rcases hx with hx_le | hlam_le
  · have harg : ((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam + x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hscale.le (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos harg, mul_zero, Complex.ofReal_zero]
  · have harg : ((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam - x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hscale.le (by linarith)
    rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul, Complex.ofReal_zero]

private theorem interiorCutoffFun_contDiff {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (interiorCutoffFun lam hl n) := by
  change ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
    (((Real.smoothTransition (((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam - x)) *
      Real.smoothTransition (((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam + x))) : ℝ) : ℂ))
  refine Complex.ofRealCLM.contDiff.comp ?_
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
      Real.smoothTransition (((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam - x))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ =>
      Real.smoothTransition (((n : ℝ) + (Nat.ceil (3 / lam) : ℝ)) * (lam + x))) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id))
  exact h1.mul h2

private theorem interiorCutoffFun_hasCompactSupport {lam : ℝ} (hl : 0 < lam) (n : ℕ) :
    HasCompactSupport (interiorCutoffFun lam hl n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -lam) (b := lam)) ?_
  intro x hx
  by_contra hnot
  exact hx (interiorCutoffFun_eq_zero_of_not_Ioo hl n (fun h => hnot (Set.Ioo_subset_Icc_self h)))

private theorem smoothTransition_deriv_bound :
    ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      (∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M₁) ∧
      (∀ t : ℝ, ‖deriv (deriv Real.smoothTransition) t‖ ≤ M₂) := by
  have hd1 : Continuous (deriv Real.smoothTransition) :=
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2.continuous
  have hd2 : Continuous (deriv (deriv Real.smoothTransition)) :=
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2).2.continuous
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hd1.continuousOn
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hd2.continuousOn
  refine ⟨max 0 M₁, max 0 M₂, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (hM₁ t ht).trans (le_max_right _ _)
    · have hzero : deriv Real.smoothTransition t = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht0 | ht1
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [Iio_mem_nhds ht0] with s hs
            exact Real.smoothTransition.zero_of_nonpos hs.le
          rw [hev.deriv_eq]
          simp
        · have hev : Real.smoothTransition =ᶠ[𝓝 t] 1 := by
            filter_upwards [Ioi_mem_nhds ht1] with s hs
            exact Real.smoothTransition.one_of_one_le hs.le
          rw [hev.deriv_eq]
          simp
      rw [hzero, norm_zero]
      exact le_max_left _ _
  · intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (hM₂ t ht).trans (le_max_right _ _)
    · have hzero : deriv (deriv Real.smoothTransition) t = 0 := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with ht0 | ht1
        · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [Iio_mem_nhds ht0] with s hs
            have hev0 : Real.smoothTransition =ᶠ[𝓝 s] 0 := by
              filter_upwards [Iio_mem_nhds hs] with y hy
              exact Real.smoothTransition.zero_of_nonpos hy.le
            rw [hev0.deriv_eq]
            simp
          rw [hev.deriv_eq]
          simp
        · have hev : deriv Real.smoothTransition =ᶠ[𝓝 t] 0 := by
            filter_upwards [Ioi_mem_nhds ht1] with s hs
            have hev1 : Real.smoothTransition =ᶠ[𝓝 s] 1 := by
              filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hs)] with y hy
              exact Real.smoothTransition.one_of_one_le (le_of_lt (Set.mem_Ioi.mp hy))
            rw [hev1.deriv_eq]
            simp
          rw [hev.deriv_eq]
          simp
      rw [hzero, norm_zero]
      exact le_max_left _ _

private theorem schwartz_vanish_boundary_bound {lam : ℝ} (hl : 0 < lam) (g : 𝓢)
    (hgP : g lam = 0) (hgM : g (-lam) = 0) :
    ∃ K0 : ℝ, 0 ≤ K0 ∧
      (∀ x ∈ Set.Icc (-lam) lam, ‖g x‖ ≤ K0 * (lam - x)) ∧
      (∀ x ∈ Set.Icc (-lam) lam, ‖g x‖ ≤ K0 * (lam + x)) := by
  have hd_cont : Continuous (deriv (g : ℝ → ℂ)) :=
    (contDiff_infty_iff_deriv.mp g.smooth').2.continuous
  obtain ⟨K0, hK0⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam) lam)).exists_bound_of_continuousOn
    hd_cont.continuousOn
  have hg_diff : Differentiable ℝ (g : ℝ → ℂ) :=
    (contDiff_infty_iff_deriv.mp g.smooth').1
  refine ⟨max 0 K0, le_max_left _ _, ?_, ?_⟩
  · intro x hx
    have hconv := (convex_Icc (-lam) lam).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hg_diff.differentiableAt)
      (fun y hy => (hK0 y hy).trans (le_max_right 0 K0))
      ⟨hx.1, hx.2⟩ ⟨by linarith [hl], le_rfl⟩
    simpa [hgP, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.2)] using hconv
  · intro x hx
    have hconv := (convex_Icc (-lam) lam).norm_image_sub_le_of_norm_deriv_le
      (fun y _ => hg_diff.differentiableAt)
      (fun y hy => (hK0 y hy).trans (le_max_right 0 K0))
      ⟨hx.1, hx.2⟩ ⟨le_rfl, by linarith [hl]⟩
    have hdist : |-lam - x| = lam + x := by
      rw [show -lam - x = -(lam + x) by ring, abs_neg,
        abs_of_nonneg (by linarith [hx.1])]
    simpa [hgM, hdist] using hconv

private theorem smoothCutoff_deriv_formulas (lam s scale x : ℝ) (hs_sq : s ^ 2 = 1)
    (g : 𝓢) (χ_fun : ℝ → ℂ)
    (hcut_eq : χ_fun =ᶠ[𝓝 x] fun y : ℝ => (Real.smoothTransition (scale * (lam - s * y)) : ℂ) * g y) :
    let φ : ℝ → ℝ := fun y => Real.smoothTransition (scale * (lam - s * y))
    deriv φ x = (-s * scale) * deriv Real.smoothTransition (scale * (lam - s * x)) ∧
    deriv (deriv φ) x = scale ^ 2 * deriv (deriv Real.smoothTransition) (scale * (lam - s * x)) ∧
    deriv χ_fun x = ((deriv φ x : ℝ) : ℂ) * g x + (φ x : ℂ) * deriv (g : ℝ → ℂ) x ∧
    deriv (deriv χ_fun) x = ((deriv (deriv φ) x : ℝ) : ℂ) * g x +
      2 * ((deriv φ x : ℝ) : ℂ) * deriv (g : ℝ → ℂ) x +
      (φ x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x := by
  intro φ
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hφ1_fn : deriv φ = fun y => (-s * scale) * deriv Real.smoothTransition (scale * (lam - s * y)) := by
    funext y
    have ha : HasDerivAt (fun z => scale * (lam - s * z)) (-s * scale) y := by
      simpa [mul_comm, mul_assoc, neg_mul] using
        ((hasDerivAt_const y lam).sub ((hasDerivAt_id y).const_mul s)).const_mul scale
    have hdiff : DifferentiableAt ℝ Real.smoothTransition (scale * (lam - s * y)) :=
      (Real.smoothTransition.contDiffAt (n := 1)).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun z : ℝ => Real.smoothTransition (scale * (lam - s * z)))
        (deriv Real.smoothTransition (scale * (lam - s * y)) * (-s * scale)) y := by
      simpa [Function.comp_def] using hdiff.hasDerivAt.comp y ha
    calc
      deriv φ y = deriv (fun z => Real.smoothTransition (scale * (lam - s * z))) y := rfl
      _ = deriv Real.smoothTransition (scale * (lam - s * y)) * (-s * scale) := hcomp.deriv
      _ = (-s * scale) * deriv Real.smoothTransition (scale * (lam - s * y)) := by ring
  have hφ1 : deriv φ x = (-s * scale) * deriv Real.smoothTransition (scale * (lam - s * x)) :=
    congrFun hφ1_fn x
  have hφC_deriv : ∀ y : ℝ,
      deriv (fun z : ℝ => (φ z : ℂ)) y = ((deriv φ y : ℝ) : ℂ) := fun y =>
    ((hφ_cd.contDiffAt (x := y)).differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.deriv
  have hφ2 : deriv (deriv φ) x =
      scale ^ 2 * deriv (deriv Real.smoothTransition) (scale * (lam - s * x)) := by
    rw [hφ1_fn]
    have hd1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv Real.smoothTransition) :=
      (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2
    have ha : HasDerivAt (fun y => scale * (lam - s * y)) (-s * scale) x := by
      simpa [mul_comm, mul_assoc, neg_mul] using
        ((hasDerivAt_const x lam).sub ((hasDerivAt_id x).const_mul s)).const_mul scale
    have hdiff : DifferentiableAt ℝ (deriv Real.smoothTransition)
        (scale * (lam - s * x)) := hd1_cd.contDiffAt.differentiableAt (by norm_num)
    have hmul := (hdiff.hasDerivAt.comp x ha).const_mul (-s * scale)
    have hderiv : deriv (fun y => (-s * scale) * deriv Real.smoothTransition
        (scale * (lam - s * y))) x =
        (-s * scale) * (deriv (deriv Real.smoothTransition)
          (scale * (lam - s * x)) * (-s * scale)) := by
      simpa [Function.comp_def] using hmul.deriv
    rw [hderiv]
    calc (-s * scale) * (deriv (deriv Real.smoothTransition) (scale * (lam - s * x)) * (-s * scale))
        = (s ^ 2) * scale ^ 2 * deriv (deriv Real.smoothTransition) (scale * (lam - s * x)) := by ring
      _ = scale ^ 2 * deriv (deriv Real.smoothTransition) (scale * (lam - s * x)) := by rw [hs_sq, one_mul]
  have hχ1_fn : deriv (fun y => (φ y : ℂ) * g y) = fun y =>
      ((deriv φ y : ℝ) : ℂ) * g y + (φ y : ℂ) * deriv (g : ℝ → ℂ) y := by
    funext y
    have hd1 : HasDerivAt (fun z : ℝ => (φ z : ℂ)) ((deriv φ y : ℝ) : ℂ) y :=
      (hφ_cd.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp
    have hd2 : HasDerivAt (g : ℝ → ℂ) (deriv (g : ℝ → ℂ) y) y :=
      (g.smooth'.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
    exact (hd1.mul hd2).deriv
  have hχ1 : deriv χ_fun x = ((deriv φ x : ℝ) : ℂ) * g x +
      (φ x : ℂ) * deriv (g : ℝ → ℂ) x := by
    rw [hcut_eq.deriv_eq]; exact congrFun hχ1_fn x
  have hχ2 : deriv (deriv χ_fun) x =
      ((deriv (deriv φ) x : ℝ) : ℂ) * g x +
        2 * ((deriv φ x : ℝ) : ℂ) * deriv (g : ℝ → ℂ) x +
        (φ x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x := by
    rw [hcut_eq.deriv.deriv_eq, hχ1_fn]
    have hφ_d_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv φ) :=
      (contDiff_infty_iff_deriv.mp hφ_cd).2
    have hφ_d_cdC : ContDiff ℝ (⊤ : ℕ∞) (fun y => ((deriv φ y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hφ_d_cd
    have hφ_cdC : ContDiff ℝ (⊤ : ℕ∞) (fun y => (φ y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hφ_cd
    have hg_d_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (g : ℝ → ℂ)) :=
      (contDiff_infty_iff_deriv.mp g.smooth').2
    have hpart1 : HasDerivAt (fun y => ((deriv φ y : ℝ) : ℂ) * g y)
        (deriv (fun y => ((deriv φ y : ℝ) : ℂ)) x * g x +
          ((deriv φ x : ℝ) : ℂ) * deriv (g : ℝ → ℂ) x) x :=
      ((hφ_d_cdC.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt.mul
        ((g.smooth'.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt
    have hpart2 : HasDerivAt (fun y => (φ y : ℂ) * deriv (g : ℝ → ℂ) y)
        (deriv (fun y => (φ y : ℂ)) x * deriv (g : ℝ → ℂ) x +
          (φ x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x) x :=
      ((hφ_cdC.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt.mul
        ((hg_d_cd.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt
    rw [show (fun y => ((deriv φ y : ℝ) : ℂ) * g y + (φ y : ℂ) * deriv (g : ℝ → ℂ) y) =
        (fun y => ((deriv φ y : ℝ) : ℂ) * g y) + (fun y => (φ y : ℂ) * deriv (g : ℝ → ℂ) y) from rfl,
      (hpart1.add hpart2).deriv]
    have hφ2C : deriv (fun y => ((deriv φ y : ℝ) : ℂ)) x = ((deriv (deriv φ) x : ℝ) : ℂ) :=
      (hφ_d_cd.contDiffAt.differentiableAt (by norm_num)).hasDerivAt.ofReal_comp.deriv
    rw [hφ2C, hφC_deriv x]
    generalize (deriv (deriv φ) x) = d2φ
    generalize (deriv φ x) = d1φ
    generalize (φ x) = p0
    generalize (g x) = g0
    generalize (deriv (g : ℝ → ℂ) x) = dg1
    generalize (deriv (deriv (g : ℝ → ℂ)) x) = dg2
    ring
  exact ⟨hφ1, hφ2, hχ1, hχ2⟩

private theorem commutator_norm_step {p x v φ0 φ1 φ2 scale lam M₁ M₂ K0 B0 B1 B2 : ℝ}
    {g0 g1 g2 χ0 : ℂ}
    (hl : 0 < lam) (hscale : 0 < scale) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hB1 : 0 ≤ B1)
    (hv_nn : 0 ≤ v) (hV_bd : v ≤ (2 * Real.pi * lam) ^ 2 * lam ^ 2)
    (hx_abs : |x| ≤ lam) (hp_bd : |p| ≤ lam ^ 2)
    (hp_sc : |p| * scale ≤ 2 * lam) (hp_sc2 : |p| * scale ^ 2 * ‖g0‖ ≤ 2 * lam * K0)
    (hsc_g : scale * ‖g0‖ ≤ K0)
    (hφ0_bd : ‖(φ0 : ℂ)‖ ≤ 1) (hφ1_bd : ‖φ1‖ ≤ scale * M₁) (hφ2_bd : ‖φ2‖ ≤ scale ^ 2 * M₂)
    (hgx1 : ‖g1‖ ≤ B1) (hgx2 : ‖g2‖ ≤ B2) (hχ_bd : ‖χ0‖ ≤ B0) :
    ‖-(p : ℂ) * ((φ2 : ℂ) * g0 + 2 * (φ1 : ℂ) * g1 + (φ0 : ℂ) * g2) +
        2 * (x : ℂ) * ((φ1 : ℂ) * g0 + (φ0 : ℂ) * g1) + (v : ℂ) * χ0‖ ≤
      lam ^ 2 * B2 + (4 * lam * M₁ + 2 * lam) * B1 +
        (2 * lam * K0 * M₂ + 2 * lam * K0 * M₁ + (2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0) := by
  have hφ0_r : ‖φ0‖ ≤ 1 := by simpa only [Complex.norm_real] using hφ0_bd
  calc ‖-(p : ℂ) * ((φ2 : ℂ) * g0 + 2 * (φ1 : ℂ) * g1 + (φ0 : ℂ) * g2) +
        2 * (x : ℂ) * ((φ1 : ℂ) * g0 + (φ0 : ℂ) * g1) + (v : ℂ) * χ0‖
      ≤ ‖-(p : ℂ) * ((φ2 : ℂ) * g0 + 2 * (φ1 : ℂ) * g1 + (φ0 : ℂ) * g2)‖ +
        ‖2 * (x : ℂ) * ((φ1 : ℂ) * g0 + (φ0 : ℂ) * g1)‖ + ‖(v : ℂ) * χ0‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    _ ≤ (2 * lam * K0 * M₂ + 4 * lam * M₁ * B1 + lam ^ 2 * B2) +
          (2 * lam * K0 * M₁ + 2 * lam * B1) + ((2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0) := by
        refine add_le_add (add_le_add ?_ ?_) ?_
        · rw [norm_mul, norm_neg, Complex.norm_real]
          calc |p| * ‖(φ2 : ℂ) * g0 + 2 * (φ1 : ℂ) * g1 + (φ0 : ℂ) * g2‖
              ≤ |p| * (‖(φ2 : ℂ) * g0‖ + ‖2 * (φ1 : ℂ) * g1‖ + ‖(φ0 : ℂ) * g2‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ = |p| * ‖φ2‖ * ‖g0‖ + 2 * (|p| * ‖φ1‖) * ‖g1‖ + |p| * ‖φ0‖ * ‖g2‖ := by
                simp only [norm_mul, Complex.norm_real, Complex.norm_ofNat]; ring
            _ ≤ (|p| * (scale ^ 2 * M₂) * ‖g0‖) + 2 * (|p| * (scale * M₁)) * B1 + (lam ^ 2 * 1 * B2) := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hφ2_bd (abs_nonneg _)) (norm_nonneg _)
                · exact mul_le_mul (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hφ1_bd (abs_nonneg _)) zero_le_two)
                    hgx1 (norm_nonneg _) (mul_nonneg zero_le_two
                      (mul_nonneg (abs_nonneg _) (mul_nonneg hscale.le hM₁)))
                · exact mul_le_mul (mul_le_mul hp_bd hφ0_r (norm_nonneg _) (sq_nonneg _))
                    hgx2 (norm_nonneg _) (mul_nonneg (sq_nonneg _) zero_le_one)
            _ = (|p| * scale ^ 2 * ‖g0‖) * M₂ + 2 * (|p| * scale) * M₁ * B1 + lam ^ 2 * B2 := by ring
            _ ≤ (2 * lam * K0) * M₂ + 2 * (2 * lam) * M₁ * B1 + lam ^ 2 * B2 := by
                refine add_le_add_left (add_le_add ?_ ?_) _
                · exact mul_le_mul_of_nonneg_right hp_sc2 hM₂
                · exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_sc zero_le_two) hM₁)
                    hB1
            _ = 2 * lam * K0 * M₂ + 4 * lam * M₁ * B1 + lam ^ 2 * B2 := by ring
        · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real]
          calc 2 * |x| * ‖(φ1 : ℂ) * g0 + (φ0 : ℂ) * g1‖
              ≤ 2 * lam * (‖φ1‖ * ‖g0‖ + ‖φ0‖ * ‖g1‖) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hx_abs zero_le_two) ?_
                  (norm_nonneg _) (mul_nonneg zero_le_two hl.le)
                calc ‖(φ1 : ℂ) * g0 + (φ0 : ℂ) * g1‖
                    ≤ ‖(φ1 : ℂ) * g0‖ + ‖(φ0 : ℂ) * g1‖ := norm_add_le _ _
                  _ = ‖φ1‖ * ‖g0‖ + ‖φ0‖ * ‖g1‖ := by simp only [norm_mul, Complex.norm_real]
            _ ≤ 2 * lam * ((scale * M₁) * ‖g0‖ + 1 * B1) := by
                refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (mul_nonneg zero_le_two hl.le)
                · exact mul_le_mul_of_nonneg_right hφ1_bd (norm_nonneg _)
                · exact mul_le_mul hφ0_r hgx1 (norm_nonneg _) zero_le_one
            _ = 2 * lam * M₁ * (scale * ‖g0‖) + 2 * lam * B1 := by ring
            _ ≤ 2 * lam * M₁ * K0 + 2 * lam * B1 := by
                refine add_le_add_left (mul_le_mul_of_nonneg_left hsc_g ?_) _
                exact mul_nonneg (mul_nonneg zero_le_two hl.le) hM₁
            _ = 2 * lam * K0 * M₁ + 2 * lam * B1 := by ring
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_nn]
          exact mul_le_mul hV_bd hχ_bd (norm_nonneg _) (by positivity)
    _ = lam ^ 2 * B2 + (4 * lam * M₁ + 2 * lam) * B1 +
          (2 * lam * K0 * M₂ + 2 * lam * K0 * M₁ + (2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0) := by
        ring

private theorem interiorCutoff_commutator_bound_side {lam : ℝ} (hl : 0 < lam)
    (g : 𝓢) (scale M₁ M₂ K0 B0 B1 B2 : ℝ)
    (hscale : 0 < scale) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hK0 : 0 ≤ K0)
    (hB1 : 0 ≤ B1)
    (hσ1 : ∀ t : ℝ, ‖deriv Real.smoothTransition t‖ ≤ M₁)
    (hσ2 : ∀ t : ℝ, ‖deriv (deriv Real.smoothTransition) t‖ ≤ M₂)
    (s x : ℝ) (hs : s = 1 ∨ s = -1)
    (hx : x ∈ Set.Icc (-lam) lam)
    (hgx1 : ‖deriv (g : ℝ → ℂ) x‖ ≤ B1)
    (hgx2 : ‖deriv (deriv (g : ℝ → ℂ)) x‖ ≤ B2)
    (hside_bd : ‖g x‖ ≤ K0 * (lam - s * x))
    (hx_near : lam - s * x ≤ 1 / scale)
    (χ_fun : ℝ → ℂ)
    (hcut_eq : χ_fun =ᶠ[𝓝 x] fun y : ℝ => (Real.smoothTransition (scale * (lam - s * y)) : ℂ) * g y)
    (hχ_bd : ‖χ_fun x‖ ≤ B0) :
    ‖-(principalCoeff lam x : ℂ) * deriv (deriv χ_fun) x +
        2 * (x : ℂ) * deriv χ_fun x + (potentialCoeff lam x : ℂ) * χ_fun x‖ ≤
      lam ^ 2 * B2 + (4 * lam * M₁ + 2 * lam) * B1 +
        (2 * lam * K0 * M₂ + 2 * lam * K0 * M₁ + (2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0) := by
  let φ : ℝ → ℝ := fun y => Real.smoothTransition (scale * (lam - s * y))
  have hs0 : ‖(φ x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  obtain ⟨hφ1, hφ2, hχ1, hχ2⟩ := smoothCutoff_deriv_formulas lam s scale x hs_sq g χ_fun hcut_eq
  have hlam_m_nn : 0 ≤ lam - s * x := by
    rcases hs with rfl | rfl <;> [linarith [hx.2]; linarith [hx.1]]
  have hlam_p_le : lam + s * x ≤ 2 * lam := by
    rcases hs with rfl | rfl <;> [linarith [hx.2]; linarith [hx.1]]
  have hp_fac : principalCoeff lam x = (lam - s * x) * (lam + s * x) := by
    unfold principalCoeff
    calc lam ^ 2 - x ^ 2 = lam ^ 2 - (s ^ 2) * x ^ 2 := by rw [hs_sq, one_mul]
      _ = (lam - s * x) * (lam + s * x) := by ring
  have hp_bd : |principalCoeff lam x| ≤ lam ^ 2 := by
    unfold principalCoeff; rw [abs_of_nonneg (sub_nonneg.mpr (sq_le_sq' hx.1 hx.2))]; linarith [sq_nonneg x]
  have hp_nn : 0 ≤ (lam - s * x) * (lam + s * x) := by
    rw [← hp_fac]; unfold principalCoeff; exact sub_nonneg.mpr (sq_le_sq' hx.1 hx.2)
  have hp_sc : |principalCoeff lam x| * scale ≤ 2 * lam := by
    rw [hp_fac, abs_of_nonneg hp_nn]
    calc ((lam - s * x) * (lam + s * x)) * scale = (lam + s * x) * ((lam - s * x) * scale) := by ring
      _ ≤ (2 * lam) * ((1 / scale) * scale) := by
          refine mul_le_mul hlam_p_le (mul_le_mul_of_nonneg_right hx_near hscale.le)
            (mul_nonneg hlam_m_nn hscale.le) (by linarith [hl])
      _ = 2 * lam := by field_simp [hscale.ne']
  have hp_sc2 : |principalCoeff lam x| * scale ^ 2 * ‖g x‖ ≤ 2 * lam * K0 := by
    have hsq : x ^ 2 ≤ lam ^ 2 := sq_le_sq' hx.1 hx.2
    have hp_nn : 0 ≤ (lam - s * x) * (lam + s * x) := by
      rw [← hp_fac]; unfold principalCoeff; exact sub_nonneg.mpr hsq
    rw [hp_fac, abs_of_nonneg hp_nn]
    calc ((lam - s * x) * (lam + s * x)) * scale ^ 2 * ‖g x‖
        ≤ ((lam - s * x) * (lam + s * x)) * scale ^ 2 * (K0 * (lam - s * x)) :=
          mul_le_mul_of_nonneg_left hside_bd (mul_nonneg hp_nn (sq_nonneg _))
      _ = (lam + s * x) * K0 * ((lam - s * x) * scale) ^ 2 := by ring
      _ ≤ (2 * lam) * K0 * 1 ^ 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hlam_p_le hK0)
            (pow_le_pow_left₀ (mul_nonneg hlam_m_nn hscale.le) ?_ 2)
            (sq_nonneg _) (mul_nonneg (by linarith [hl]) hK0)
          calc (lam - s * x) * scale ≤ (1 / scale) * scale :=
                mul_le_mul_of_nonneg_right hx_near hscale.le
            _ = 1 := by field_simp [hscale.ne']
      _ = 2 * lam * K0 := by ring
  have hsc_g : scale * ‖g x‖ ≤ K0 := by
    calc scale * ‖g x‖ ≤ scale * (K0 * (lam - s * x)) :=
          mul_le_mul_of_nonneg_left hside_bd hscale.le
      _ = K0 * ((lam - s * x) * scale) := by ring
      _ ≤ K0 * 1 := mul_le_mul_of_nonneg_left (by
          calc (lam - s * x) * scale ≤ (1 / scale) * scale :=
                mul_le_mul_of_nonneg_right hx_near hscale.le
            _ = 1 := by field_simp [hscale.ne']) hK0
      _ = K0 := mul_one _
  have hφ1_bd : ‖deriv φ x‖ ≤ scale * M₁ := by
    rw [hφ1, norm_mul, norm_mul, norm_neg, Real.norm_eq_abs, hs_abs, one_mul,
      Real.norm_of_nonneg hscale.le]
    exact mul_le_mul_of_nonneg_left (hσ1 _) hscale.le
  have hφ2_bd : ‖deriv (deriv φ) x‖ ≤ scale ^ 2 * M₂ := by
    rw [hφ2, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hσ2 _) (sq_nonneg _)
  have hx_abs : |x| ≤ lam := abs_le.mpr hx
  have hV_bd : potentialCoeff lam x ≤ (2 * Real.pi * lam) ^ 2 * lam ^ 2 := by
    unfold potentialCoeff; exact mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) (sq_nonneg _)
  have hV_nn : 0 ≤ potentialCoeff lam x := by unfold potentialCoeff; positivity
  rw [hχ1, hχ2]
  exact commutator_norm_step hl hscale hM₁ hM₂ hB1 hV_nn hV_bd hx_abs hp_bd hp_sc hp_sc2 hsc_g
    hs0 hφ1_bd hφ2_bd hgx1 hgx2 hχ_bd

private theorem timeProj_vanishing_weak {lam : ℝ} (hl : 0 < lam) {ξ : L²}
    (hξ : ξ ∈ (prolateWMax lam).domain) (g : 𝓢) (hgP : g lam = 0) (hgM : g (-lam) = 0) :
    ⟪prolateTimeProj lam (prolateWMax lam ⟨ξ, hξ⟩), schwartzToL2 g⟫_ℂ =
      ⟪prolateTimeProj lam ξ, prolateSchwartzToL2 lam g⟫_ℂ := by
  let χ : ℕ → 𝓢 := fun n =>
    (interiorCutoffFun_hasCompactSupport hl n).mul_right.toSchwartzMap
      ((interiorCutoffFun_contDiff hl n).mul g.smooth')
  let scale : ℕ → ℝ := fun n => (n : ℝ) + (Nat.ceil (3 / lam) : ℝ)
  have hscale_ge : ∀ n : ℕ, 3 ≤ lam * scale n := fun n => interiorCutoff_scale_ge hl n
  have hscale_pos : ∀ n : ℕ, 0 < scale n := fun n => by
    have := hscale_ge n; nlinarith [hl]
  have hχ_eq : ∀ n (x : ℝ), χ n x = interiorCutoffFun lam hl n x * g x := fun _ _ => rfl
  have hpair : ∀ n : ℕ,
      ⟪prolateWMax lam ⟨ξ, hξ⟩, schwartzToL2 (χ n)⟫_ℂ =
        ⟪ξ, prolateSchwartzToL2 lam (χ n)⟫_ℂ := by
    intro n
    have hdom : schwartzToL2 (χ n) ∈ (prolateCore lam).domain := by
      rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨χ n, rfl⟩
    have hadj := adjoint_isFormalAdjoint (T := prolateCore lam) (prolateCore_hasDenseDomain lam)
      ⟨ξ, hξ⟩ ⟨schwartzToL2 (χ n), hdom⟩
    rw [prolateCore_apply lam (χ n) hdom] at hadj
    change ⟪(prolateCore lam)† ⟨ξ, hξ⟩, schwartzToL2 (χ n)⟫_ℂ =
      ⟪ξ, prolateSchwartzToL2 lam (χ n)⟫_ℂ
    simpa [prolateWMax] using hadj
  obtain ⟨M₁, M₂, hM₁, hM₂, hσ1, hσ2⟩ := smoothTransition_deriv_bound
  obtain ⟨K0, hK0, hg_bdR, hg_bdL⟩ := schwartz_vanish_boundary_bound hl g hgP hgM
  obtain ⟨Kg0, hKg0⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam) lam)).exists_bound_of_continuousOn
    g.continuous.continuousOn
  obtain ⟨Kg1, hKg1⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam) lam)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp g.smooth').2.continuous.continuousOn
  obtain ⟨Kg2, hKg2⟩ := (isCompact_Icc : IsCompact (Set.Icc (-lam) lam)).exists_bound_of_continuousOn
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp g.smooth').2).2.continuous.continuousOn
  let B0 : ℝ := max 0 Kg0
  let B1 : ℝ := max 0 Kg1
  let B2 : ℝ := max 0 Kg2
  let K_W : ℝ := lam ^ 2 * B2 + (4 * lam * M₁ + 2 * lam) * B1 +
      (2 * lam * K0 * M₂ + 2 * lam * K0 * M₁ + (2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0)
  have hχ_bd : ∀ n (x : ℝ), ‖χ n x‖ ≤
      (Set.Icc (-lam) lam).indicator (fun _ => B0) x := by
    intro n x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, hχ_eq, norm_mul]
      have hcut : ‖interiorCutoffFun lam hl n x‖ ≤ 1 := by
        dsimp [interiorCutoffFun]
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
        exact (mul_le_mul (Real.smoothTransition.le_one _)
          (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one).trans_eq (mul_one 1)
      calc ‖interiorCutoffFun lam hl n x‖ * ‖g x‖ ≤ 1 * B0 :=
            mul_le_mul hcut ((hKg0 x hx).trans (le_max_right _ _)) (norm_nonneg _) zero_le_one
        _ = B0 := one_mul _
    · rw [Set.indicator_of_notMem hx, hχ_eq,
        interiorCutoffFun_eq_zero_of_not_Ioo hl n (fun h => hx (Set.Ioo_subset_Icc_self h)),
        zero_mul, norm_zero]
  have hχ_tend : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ => χ n x) atTop
        (𝓝 ((Set.Icc (-lam) lam).indicator (fun t => g t) x)) := by
    have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ lam ∧ x ≠ -lam := by
      simp only [ae_iff, not_and_or, not_ne_iff]
      have hU : {x : ℝ | x = lam ∨ x = -lam} = ({lam} : Set ℝ) ∪ {-lam} := rfl
      rw [hU, measure_union_null (measure_singleton lam) (measure_singleton (-lam))]
    filter_upwards [hae_ne] with x hne
    by_cases hx : x ∈ Set.Ioo (-lam) lam
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (lam - x) (lam + x))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
      have hmin : 0 < min (lam - x) (lam + x) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
      have hs : 1 ≤ scale n * min (lam - x) (lam + x) := by
        have hgt : 1 / min (lam - x) (lam + x) < scale n := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          have : 0 ≤ (Nat.ceil (3 / lam) : ℝ) := Nat.cast_nonneg _
          dsimp [scale]; linarith
        exact (div_lt_iff₀ hmin).mp hgt |>.le
      have h1 : 1 ≤ scale n * (lam - x) :=
        hs.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (hscale_pos n).le)
      have h2 : 1 ≤ scale n * (lam + x) :=
        hs.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (hscale_pos n).le)
      rw [hχ_eq]
      dsimp [interiorCutoffFun]
      rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
        mul_one, Complex.ofReal_one, one_mul]
    · have hnotIcc : x ∉ Set.Icc (-lam) lam := fun h => by
        rcases eq_or_lt_of_le h.1 with rfl | h1
        · exact hne.2 rfl
        · rcases eq_or_lt_of_le h.2 with rfl | h2
          · exact hne.1 rfl
          · exact hx ⟨h1, h2⟩
      rw [Set.indicator_of_notMem hnotIcc]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      rw [hχ_eq, interiorCutoffFun_eq_zero_of_not_Ioo hl n hx, zero_mul]
  have hWχ_bd : ∀ n (x : ℝ), ‖prolateSchwartz lam (χ n) x‖ ≤
      (Set.Icc (-lam) lam).indicator (fun _ => K_W) x := by
    intro n x
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · rw [Set.indicator_of_mem hx, prolateSchwartz_apply_expanded]
      have hχnx : ‖χ n x‖ ≤ B0 := by
        have := hχ_bd n x; rwa [Set.indicator_of_mem hx] at this
      have hb1 : 0 ≤ B1 := le_max_left _ _
      by_cases hxR : lam - 1 / scale n ≤ x
      · have hopen : Set.Ioi (-lam + 1 / scale n) ∈ 𝓝 x := by
          refine Ioi_mem_nhds ?_
          have h3 := hscale_ge n
          have : 2 / scale n < lam := by
            rw [div_lt_iff₀ (hscale_pos n)]; linarith
          have hgap : -lam + 1 / scale n < lam - 1 / scale n := by
            have ha : 1 / scale n < lam := by
              rw [div_lt_iff₀ (hscale_pos n)]
              linarith
            linarith
          exact lt_of_lt_of_le hgap hxR
        have hcut_eq : (χ n : ℝ → ℂ) =ᶠ[𝓝 x]
            (fun y : ℝ => (Real.smoothTransition (scale n * (lam - 1 * y)) : ℂ) * g y) := by
          filter_upwards [hopen] with y hy
          change -lam + 1 / scale n < y at hy
          have harg' : 1 / scale n < lam + y := by linarith
          have harg : 1 ≤ scale n * (lam + y) := by
            have h := (div_lt_iff₀ (hscale_pos n)).mp harg'
            simpa [mul_comm] using h.le
          rw [hχ_eq]
          dsimp [interiorCutoffFun]
          rw [Real.smoothTransition.one_of_one_le harg, mul_one, one_mul]
        simpa [K_W, principalCoeff] using interiorCutoff_commutator_bound_side hl g (scale n) M₁ M₂ K0 B0 B1 B2
          (hscale_pos n) hM₁ hM₂ hK0 hb1 hσ1 hσ2 1 x (Or.inl rfl) hx
          ((hKg1 x hx).trans (le_max_right _ _))
          ((hKg2 x hx).trans (le_max_right _ _)) (by simpa using hg_bdR x hx)
          (by linarith) (χ n : ℝ → ℂ) hcut_eq hχnx
      · by_cases hxL : x ≤ -lam + 1 / scale n
        · have hopen : Set.Iio (lam - 1 / scale n) ∈ 𝓝 x := by
            refine Iio_mem_nhds ?_
            have h3 := hscale_ge n
            have : 2 / scale n < lam := by
              rw [div_lt_iff₀ (hscale_pos n)]; linarith
            have ha : 1 / scale n < lam := by
              rw [div_lt_iff₀ (hscale_pos n)]
              linarith
            linarith
          have hcut_eq : (χ n : ℝ → ℂ) =ᶠ[𝓝 x]
              (fun y : ℝ => (Real.smoothTransition (scale n * (lam - (-1) * y)) : ℂ) * g y) := by
            filter_upwards [hopen] with y hy
            change y < lam - 1 / scale n at hy
            have harg' : 1 / scale n < lam - y := by linarith
            have harg : 1 ≤ scale n * (lam - y) := by
              have h := (div_lt_iff₀ (hscale_pos n)).mp harg'
              simpa [mul_comm] using h.le
            rw [hχ_eq]
            dsimp [interiorCutoffFun]
            rw [Real.smoothTransition.one_of_one_le harg, one_mul, neg_mul, sub_neg_eq_add]
            congr 1
            dsimp [scale]
            ring
          simpa [K_W, principalCoeff] using interiorCutoff_commutator_bound_side hl g (scale n) M₁ M₂ K0 B0 B1 B2
            (hscale_pos n) hM₁ hM₂ hK0 hb1 hσ1 hσ2 (-1) x (Or.inr rfl) hx
            ((hKg1 x hx).trans (le_max_right _ _))
            ((hKg2 x hx).trans (le_max_right _ _)) (by simpa [neg_mul, sub_neg_eq_add] using hg_bdL x hx)
            (by linarith) (χ n : ℝ → ℂ) hcut_eq hχnx
        · push Not at hxR hxL
          have hopen : Set.Ioo (-lam + 1 / scale n) (lam - 1 / scale n) ∈ 𝓝 x :=
            Ioo_mem_nhds hxL hxR
          have hloc : (χ n : ℝ → ℂ) =ᶠ[𝓝 x] (g : ℝ → ℂ) := by
            filter_upwards [hopen] with y hy
            have h1' : 1 / scale n < lam - y := by linarith [hy.2]
            have h1 : 1 ≤ scale n * (lam - y) := by
              have h := (div_lt_iff₀ (hscale_pos n)).mp h1'
              simpa [mul_comm] using h.le
            have h2' : 1 / scale n < lam + y := by linarith [hy.1]
            have h2 : 1 ≤ scale n * (lam + y) := by
              have h := (div_lt_iff₀ (hscale_pos n)).mp h2'
              simpa [mul_comm] using h.le
            rw [hχ_eq]
            dsimp [interiorCutoffFun]
            rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
              mul_one, Complex.ofReal_one, one_mul]
          rw [hloc.eq_of_nhds, hloc.deriv_eq, hloc.deriv.deriv_eq]
          have hp_bd : |principalCoeff lam x| ≤ lam ^ 2 := by
            unfold principalCoeff; rw [abs_of_nonneg (sub_nonneg.mpr (sq_le_sq' hx.1 hx.2))]
            linarith [sq_nonneg x]
          have hx_abs : |x| ≤ lam := abs_le.mpr hx
          have hcoef_eq : ((x ^ 2 - lam ^ 2 : ℝ) : ℂ) = -(principalCoeff lam x : ℂ) := by
            simp [principalCoeff]
          have hg0_bd : ‖g x‖ ≤ B0 := (hKg0 x hx).trans (le_max_right _ _)
          have hg1_bd : ‖deriv (g : ℝ → ℂ) x‖ ≤ B1 := (hKg1 x hx).trans (le_max_right _ _)
          have hg2_bd : ‖deriv (deriv (g : ℝ → ℂ)) x‖ ≤ B2 := (hKg2 x hx).trans (le_max_right _ _)
          have hV_bd : potentialCoeff lam x ≤ (2 * Real.pi * lam) ^ 2 * lam ^ 2 := by
            unfold potentialCoeff; exact mul_le_mul_of_nonneg_left (sq_le_sq' hx.1 hx.2) (sq_nonneg _)
          rw [hcoef_eq]
          calc ‖-(principalCoeff lam x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x +
                  2 * (x : ℂ) * deriv (g : ℝ → ℂ) x + (potentialCoeff lam x : ℂ) * g x‖
              ≤ ‖-(principalCoeff lam x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x +
                  2 * (x : ℂ) * deriv (g : ℝ → ℂ) x‖ + ‖(potentialCoeff lam x : ℂ) * g x‖ :=
                norm_add_le _ _
            _ ≤ (‖-(principalCoeff lam x : ℂ) * deriv (deriv (g : ℝ → ℂ)) x‖ +
                  ‖2 * (x : ℂ) * deriv (g : ℝ → ℂ) x‖) + ‖(potentialCoeff lam x : ℂ) * g x‖ :=
                add_le_add_left (norm_add_le _ _) _
            _ ≤ lam ^ 2 * B2 + 2 * lam * B1 + (2 * Real.pi * lam) ^ 2 * lam ^ 2 * B0 := by
                refine add_le_add (add_le_add ?_ ?_) ?_
                · rw [norm_mul, norm_neg, Complex.norm_real]
                  exact mul_le_mul hp_bd hg2_bd (norm_nonneg _) (sq_nonneg _)
                · rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real]
                  exact mul_le_mul (mul_le_mul_of_nonneg_left hx_abs zero_le_two) hg1_bd
                    (norm_nonneg _) (mul_nonneg zero_le_two hl.le)
                · have hV_nonneg : 0 ≤ potentialCoeff lam x := by
                    unfold potentialCoeff
                    positivity
                  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hV_nonneg]
                  exact mul_le_mul hV_bd hg0_bd (norm_nonneg _) (by positivity)
            _ ≤ K_W := by
                dsimp [K_W]
                have _ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hl.le) (mul_nonneg hM₁ hb1)
                have _ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl.le) (mul_nonneg hK0 hM₂)
                have _ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hl.le) (mul_nonneg hK0 hM₁)
                linarith
    · rw [Set.indicator_of_notMem hx]
      have hopen : (Set.Icc (-lam) lam)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hx
      have hloc : (χ n : ℝ → ℂ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen] with y hy
        rw [hχ_eq, interiorCutoffFun_eq_zero_of_not_Ioo hl n (fun h => hy (Set.Ioo_subset_Icc_self h)),
          zero_mul]
        simp
      rw [prolateSchwartz_apply_expanded, hloc.eq_of_nhds, hloc.deriv_eq, hloc.deriv.deriv_eq]
      simp
  have hWχ_tend : ∀ᵐ x : ℝ ∂volume,
      Tendsto (fun n : ℕ => prolateSchwartz lam (χ n) x) atTop
        (𝓝 ((Set.Icc (-lam) lam).indicator (fun t => prolateSchwartz lam g t) x)) := by
    have hae_ne : ∀ᵐ x : ℝ ∂volume, x ≠ lam ∧ x ≠ -lam := by
      simp only [ae_iff, not_and_or, not_ne_iff]
      have hU : {x : ℝ | x = lam ∨ x = -lam} = ({lam} : Set ℝ) ∪ {-lam} := rfl
      rw [hU, measure_union_null (measure_singleton lam) (measure_singleton (-lam))]
    filter_upwards [hae_ne] with x hne
    by_cases hx : x ∈ Set.Ioo (-lam) lam
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Icc_self hx)]
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / min (lam - x) (lam + x))
      refine tendsto_atTop_of_eventually_const (i₀ := N + 1) fun n hn => ?_
      have hmin : 0 < min (lam - x) (lam + x) := lt_min (by linarith [hx.2]) (by linarith [hx.1])
      have hs : 1 < scale n * min (lam - x) (lam + x) := by
        have hgt : 1 / min (lam - x) (lam + x) < scale n := by
          have : (N : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          have : 0 ≤ (Nat.ceil (3 / lam) : ℝ) := Nat.cast_nonneg _
          dsimp [scale]; linarith
        exact (div_lt_iff₀ hmin).mp hgt
      have h1 : 1 < scale n * (lam - x) :=
        lt_of_lt_of_le hs (mul_le_mul_of_nonneg_left (min_le_left _ _) (hscale_pos n).le)
      have h2 : 1 < scale n * (lam + x) :=
        lt_of_lt_of_le hs (mul_le_mul_of_nonneg_left (min_le_right _ _) (hscale_pos n).le)
      have h2' : 1 / scale n < lam + x :=
        (div_lt_iff₀ (hscale_pos n)).2 (by simpa [mul_comm] using h2)
      have h1' : 1 / scale n < lam - x :=
        (div_lt_iff₀ (hscale_pos n)).2 (by simpa [mul_comm] using h1)
      have hopen : Set.Ioo (-lam + 1 / scale n) (lam - 1 / scale n) ∈ 𝓝 x := by
        refine Ioo_mem_nhds ?_ ?_
        · linarith
        · linarith
      have hloc : (χ n : ℝ → ℂ) =ᶠ[𝓝 x] (g : ℝ → ℂ) := by
        filter_upwards [hopen] with y hy
        have hy1' : 1 / scale n < lam - y := by linarith [hy.2]
        have hy2' : 1 / scale n < lam + y := by linarith [hy.1]
        have hy1 : 1 ≤ scale n * (lam - y) := by
          have h := (div_lt_iff₀ (hscale_pos n)).mp hy1'
          nlinarith [h]
        have hy2 : 1 ≤ scale n * (lam + y) := by
          have h := (div_lt_iff₀ (hscale_pos n)).mp hy2'
          nlinarith [h]
        rw [hχ_eq]
        dsimp [interiorCutoffFun]
        rw [Real.smoothTransition.one_of_one_le hy1, Real.smoothTransition.one_of_one_le hy2,
          mul_one, Complex.ofReal_one, one_mul]
      rw [prolateSchwartz_apply_expanded, prolateSchwartz_apply_expanded,
        hloc.eq_of_nhds, hloc.deriv_eq, hloc.deriv.deriv_eq]
    · have hnotIcc : x ∉ Set.Icc (-lam) lam := fun h => by
        rcases eq_or_lt_of_le h.1 with rfl | h1
        · exact hne.2 rfl
        · rcases eq_or_lt_of_le h.2 with rfl | h2
          · exact hne.1 rfl
          · exact hx ⟨h1, h2⟩
      rw [Set.indicator_of_notMem hnotIcc]
      refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
      have hopen : (Set.Icc (-lam) lam)ᶜ ∈ 𝓝 x := isClosed_Icc.isOpen_compl.mem_nhds hnotIcc
      have hloc : (χ n : ℝ → ℂ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen] with y hy
        rw [hχ_eq, interiorCutoffFun_eq_zero_of_not_Ioo hl n (fun h => hy (Set.Ioo_subset_Icc_self h)),
          zero_mul]
        simp
      rw [prolateSchwartz_apply_expanded, hloc.eq_of_nhds, hloc.deriv_eq, hloc.deriv.deriv_eq]
      simp
  have hLHS_lim : Tendsto (fun n : ℕ => ⟪prolateWMax lam ⟨ξ, hξ⟩, schwartzToL2 (χ n)⟫_ℂ) atTop
      (𝓝 ⟪prolateTimeProj lam (prolateWMax lam ⟨ξ, hξ⟩), schwartzToL2 g⟫_ℂ) := by
    let boundL : ℝ → ℝ := (Set.Icc (-lam) lam).indicator (fun x => ‖(prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x‖ * B0)
    have hboundL_int : Integrable boundL volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      have hw : IntegrableOn (prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) (Set.Icc (-lam) lam) volume :=
        ((MeasureTheory.Lp.memLp (prolateWMax lam ⟨ξ, hξ⟩)).locallyIntegrable one_le_two).integrableOn_isCompact
          isCompact_Icc
      exact hw.norm.mul_const B0
    have hlimL := tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ => fun x : ℝ => starRingEnd ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) * (χ n) x)
      (f := fun x : ℝ => starRingEnd ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) * (Set.Icc (-lam) lam).indicator g x)
      boundL ?_ hboundL_int ?_ ?_
    · have hinner_eq : ∀ n : ℕ,
          (∫ x : ℝ, starRingEnd ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) * (χ n) x) =
            ⟪prolateWMax lam ⟨ξ, hξ⟩, schwartzToL2 (χ n)⟫_ℂ := by
        intro n
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(χ n).coeFn_toLp 2 volume] with x hx
        have hx' : (schwartzToL2 (χ n) : ℝ → ℂ) x = (χ n) x := hx
        change _ = inner ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) ((schwartzToL2 (χ n) : ℝ → ℂ) x)
        rw [hx', RCLike.inner_apply, mul_comm]
      have hlim_eq :
          (∫ x : ℝ, starRingEnd ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) *
              (Set.Icc (-lam) lam).indicator (g : ℝ → ℂ) x) =
            ⟪prolateTimeProj lam (prolateWMax lam ⟨ξ, hξ⟩), schwartzToL2 g⟫_ℂ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [prolateTimeProj_coeFn lam (prolateWMax lam ⟨ξ, hξ⟩), g.coeFn_toLp 2 volume] with x hpx hgx
        have hgx' : (schwartzToL2 g : ℝ → ℂ) x = g x := hgx
        rw [hpx, hgx', RCLike.inner_apply]
        by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx, mul_comm]
      rw [hlim_eq] at hlimL
      exact hlimL.congr fun n => hinner_eq n
    · intro n
      have hp : AEStronglyMeasurable
          (fun x : ℝ => inner ℂ ((prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x) ((schwartzToL2 (χ n) : ℝ → ℂ) x))
          volume :=
        (MeasureTheory.Lp.memLp (prolateWMax lam ⟨ξ, hξ⟩)).aestronglyMeasurable.inner
          (MeasureTheory.Lp.memLp (schwartzToL2 (χ n))).aestronglyMeasurable
      refine hp.congr ?_
      filter_upwards [(χ n).coeFn_toLp 2 volume] with x hx
      have hx' : (schwartzToL2 (χ n) : ℝ → ℂ) x = (χ n) x := hx
      rw [hx', RCLike.inner_apply, mul_comm]
    · intro n
      filter_upwards with x
      rw [norm_mul, Complex.norm_conj]
      by_cases hx : x ∈ Set.Icc (-lam) lam
      · rw [show boundL x = ‖(prolateWMax lam ⟨ξ, hξ⟩ : ℝ → ℂ) x‖ * B0 by simp [boundL, hx]]
        exact mul_le_mul_of_nonneg_left (by simpa [hx] using hχ_bd n x) (norm_nonneg _)
      · have h0 : χ n x = 0 := by
          have := hχ_bd n x
          rw [Set.indicator_of_notMem hx] at this
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
        simp [boundL, hx, h0]
    · filter_upwards [hχ_tend] with x htx
      exact Tendsto.const_mul _ htx
  have hRHS_lim : Tendsto (fun n : ℕ => ⟪ξ, prolateSchwartzToL2 lam (χ n)⟫_ℂ) atTop
      (𝓝 ⟪prolateTimeProj lam ξ, prolateSchwartzToL2 lam g⟫_ℂ) := by
    let boundR : ℝ → ℝ := (Set.Icc (-lam) lam).indicator (fun x => ‖(ξ : ℝ → ℂ) x‖ * K_W)
    have hboundR_int : Integrable boundR volume := by
      rw [integrable_indicator_iff measurableSet_Icc]
      have hw : IntegrableOn (ξ : ℝ → ℂ) (Set.Icc (-lam) lam) volume :=
        ((MeasureTheory.Lp.memLp ξ).locallyIntegrable one_le_two).integrableOn_isCompact isCompact_Icc
      exact hw.norm.mul_const K_W
    have hlimR := tendsto_integral_of_dominated_convergence
      (F := fun n : ℕ => fun x : ℝ => starRingEnd ℂ ((ξ : ℝ → ℂ) x) * prolateSchwartz lam (χ n) x)
      (f := fun x : ℝ => starRingEnd ℂ ((ξ : ℝ → ℂ) x) *
        (Set.Icc (-lam) lam).indicator (fun t => prolateSchwartz lam g t) x)
      boundR ?_ hboundR_int ?_ ?_
    · have hinner_eq : ∀ n : ℕ,
          (∫ x : ℝ, starRingEnd ℂ ((ξ : ℝ → ℂ) x) * prolateSchwartz lam (χ n) x) =
            ⟪ξ, prolateSchwartzToL2 lam (χ n)⟫_ℂ := by
        intro n
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(prolateSchwartz lam (χ n)).coeFn_toLp 2 volume] with x hx
        have hx' : (prolateSchwartzToL2 lam (χ n) : ℝ → ℂ) x = prolateSchwartz lam (χ n) x := hx
        change _ = inner ℂ ((ξ : ℝ → ℂ) x) ((prolateSchwartzToL2 lam (χ n) : ℝ → ℂ) x)
        rw [hx', RCLike.inner_apply, mul_comm]
      have hlim_eq :
          (∫ x : ℝ, starRingEnd ℂ ((ξ : ℝ → ℂ) x) *
              (Set.Icc (-lam) lam).indicator (fun t => prolateSchwartz lam g t) x) =
            ⟪prolateTimeProj lam ξ, prolateSchwartzToL2 lam g⟫_ℂ := by
        rw [MeasureTheory.L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [prolateTimeProj_coeFn lam ξ, (prolateSchwartz lam g).coeFn_toLp 2 volume] with x hpx hgx
        have hgx' : (prolateSchwartzToL2 lam g : ℝ → ℂ) x = prolateSchwartz lam g x := hgx
        rw [hpx, hgx', RCLike.inner_apply]
        by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx, mul_comm]
      rw [hlim_eq] at hlimR
      exact hlimR.congr fun n => hinner_eq n
    · intro n
      have hp : AEStronglyMeasurable
          (fun x : ℝ => inner ℂ ((ξ : ℝ → ℂ) x) ((prolateSchwartzToL2 lam (χ n) : ℝ → ℂ) x))
          volume :=
        (MeasureTheory.Lp.memLp ξ).aestronglyMeasurable.inner
          (MeasureTheory.Lp.memLp (prolateSchwartzToL2 lam (χ n))).aestronglyMeasurable
      refine hp.congr ?_
      filter_upwards [(prolateSchwartz lam (χ n)).coeFn_toLp 2 volume] with x hx
      have hx' : (prolateSchwartzToL2 lam (χ n) : ℝ → ℂ) x = prolateSchwartz lam (χ n) x := hx
      rw [hx', RCLike.inner_apply, mul_comm]
    · intro n
      filter_upwards with x
      rw [norm_mul, Complex.norm_conj]
      by_cases hx : x ∈ Set.Icc (-lam) lam
      · rw [show boundR x = ‖(ξ : ℝ → ℂ) x‖ * K_W by simp [boundR, hx]]
        exact mul_le_mul_of_nonneg_left (by simpa [hx] using hWχ_bd n x) (norm_nonneg _)
      · have h0 : prolateSchwartz lam (χ n) x = 0 := by
          have := hWχ_bd n x
          rw [Set.indicator_of_notMem hx] at this
          exact norm_eq_zero.mp (le_antisymm this (norm_nonneg _))
        simp [boundR, hx, h0]
    · filter_upwards [hWχ_tend] with x htx
      exact Tendsto.const_mul _ htx
  exact tendsto_nhds_unique (hLHS_lim.congr (fun n => hpair n)) hRHS_lim

private theorem timeProj_weak_identity {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain)
    (hmax : ξ ∈ (prolateWMax lam).domain) (f : 𝓢) :
    ⟪prolateTimeProj lam (prolateWMax lam ⟨ξ, hmax⟩), schwartzToL2 f⟫_ℂ =
      ⟪prolateTimeProj lam ξ, prolateSchwartzToL2 lam f⟫_ℂ := by
  have hξ_eq := hξ
  rw [mem_W_sa_domain_iff_lagrangeGreen_zero] at hξ_eq
  rcases hξ_eq with ⟨hmax', hbp, _, hbm, _⟩
  have hmax_eq : (⟨ξ, hmax⟩ : (prolateWMax lam).domain) = ⟨ξ, hmax'⟩ := rfl
  rw [hmax_eq]
  let a : ℂ := (f lam + f (-lam)) / 2
  let b : ℂ := (f lam - f (-lam)) / (2 * (lam : ℂ))
  let linFun : ℝ → ℂ := fun x => a + b * (x : ℂ)
  have hlin_cd : ContDiff ℝ (⊤ : ℕ∞) linFun :=
    contDiff_const.add (contDiff_const.mul Complex.ofRealCLM.contDiff)
  let hLin : 𝓢 := cutoffSchwartz lam hl linFun hlin_cd
  let g : 𝓢 := f - hLin
  have hLin_eq : ∀ x ∈ Set.Icc (-lam) lam, hLin x = linFun x := by
    intro x hx
    have hxwide : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1) := by
      constructor <;> linarith [hx.1, hx.2, hl]
    change cutoffSchwartz lam hl linFun hlin_cd x = linFun x
    exact cutoffSchwartz_eq_on_Ioo lam hl linFun hlin_cd hxwide
  have hLin_W : ∀ x ∈ Set.Icc (-lam) lam,
      prolateSchwartz lam hLin x =
        a * (potentialCoeff lam x : ℂ) +
          b * ((2 * x + potentialCoeff lam x * x : ℝ) : ℂ) := by
    intro x hx
    have hxwide : x ∈ Set.Ioo (-(2 * lam + 1)) (2 * lam + 1) := by
      constructor <;> linarith [hx.1, hx.2, hl]
    change prolateSchwartz lam (cutoffSchwartz lam hl linFun hlin_cd) x = _
    rw [prolateSchwartz_cutoffSchwartz_eq_on_Ioo lam hl linFun hlin_cd hxwide]
    have hd1 : deriv linFun = fun _ : ℝ => b := by
      funext y
      change deriv (fun z : ℝ => a + b * (z : ℂ)) y = b
      have hreal : HasDerivAt (fun z : ℝ => (z : ℂ)) 1 y :=
        (hasDerivAt_id y).ofReal_comp
      have hreal_d : deriv (fun z : ℝ => (z : ℂ)) y = 1 := hreal.deriv
      have hd := ((hasDerivAt_const y a).add (hreal.const_mul b)).deriv
      change deriv (fun z : ℝ => a + b * (z : ℂ)) y = 0 + b * 1 at hd
      rw [hd]
      ring
    have hd2 : deriv (deriv linFun) x = 0 := by rw [hd1, deriv_const]
    rw [hd2, hd1]; dsimp [linFun, potentialCoeff]; push_cast; ring
  have hgP : g lam = 0 := by
    change f lam - hLin lam = 0
    rw [hLin_eq lam ⟨by linarith [hl], le_rfl⟩]
    dsimp [linFun, a, b]
    have hl0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    field_simp [hl0]; ring
  have hgM : g (-lam) = 0 := by
    change f (-lam) - hLin (-lam) = 0
    rw [hLin_eq (-lam) ⟨le_rfl, by linarith [hl]⟩]
    dsimp [linFun, a, b]
    have hl0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
    field_simp [hl0]; push_cast; ring
  have hvg := timeProj_vanishing_weak hl hmax' g hgP hgM
  have hf_sub : f = g + hLin := by ext x; simp [g]
  have hL_lin : ⟪prolateTimeProj lam (prolateWMax lam ⟨ξ, hmax'⟩), schwartzToL2 hLin⟫_ℂ =
      a * ⟪prolateWMax lam ⟨ξ, hmax'⟩, betaPlusL2 lam⟫_ℂ +
        b * ⟪prolateWMax lam ⟨ξ, hmax'⟩, betaMinusL2 lam⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_const_mul a, ← integral_const_mul b]
    have hi1 : Integrable (fun x : ℝ => a * inner ℂ (prolateWMax lam ⟨ξ, hmax'⟩ x) (betaPlusL2 lam x)) volume :=
      (MeasureTheory.L2.integrable_inner (prolateWMax lam ⟨ξ, hmax'⟩) (betaPlusL2 lam)).const_mul a
    have hi2 : Integrable (fun x : ℝ => b * inner ℂ (prolateWMax lam ⟨ξ, hmax'⟩ x) (betaMinusL2 lam x)) volume :=
      (MeasureTheory.L2.integrable_inner (prolateWMax lam ⟨ξ, hmax'⟩) (betaMinusL2 lam)).const_mul b
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [prolateTimeProj_coeFn lam (prolateWMax lam ⟨ξ, hmax'⟩), hLin.coeFn_toLp 2 volume,
      betaPlusL2_coeFn lam, betaMinusL2_coeFn lam] with x hpx hhx hbp_x hbm_x
    have hhx' : (schwartzToL2 hLin : ℝ → ℂ) x = hLin x := by
      simpa [schwartzToL2] using hhx
    rw [hpx, hhx', hbp_x, hbm_x]
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · simp only [Set.indicator_of_mem hx, RCLike.inner_apply, hLin_eq x hx, linFun]; ring
    · simp [hx]
  have hR_lin : ⟪prolateTimeProj lam ξ, prolateSchwartzToL2 lam hLin⟫_ℂ =
      a * ⟪ξ, betaPlusImageL2 lam hl⟫_ℂ +
        b * ⟪ξ, betaMinusImageL2 lam hl⟫_ℂ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
      ← integral_const_mul a, ← integral_const_mul b]
    have hi1 : Integrable (fun x : ℝ => a * inner ℂ (ξ x) (betaPlusImageL2 lam hl x)) volume :=
      (MeasureTheory.L2.integrable_inner ξ (betaPlusImageL2 lam hl)).const_mul a
    have hi2 : Integrable (fun x : ℝ => b * inner ℂ (ξ x) (betaMinusImageL2 lam hl x)) volume :=
      (MeasureTheory.L2.integrable_inner ξ (betaMinusImageL2 lam hl)).const_mul b
    rw [← integral_add hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [prolateTimeProj_coeFn lam ξ, (prolateSchwartz lam hLin).coeFn_toLp 2 volume,
      betaPlusImageL2_coeFn lam hl, betaMinusImageL2_coeFn lam hl] with x hpx hWx hbp_x hbm_x
    have hWx' : (prolateSchwartzToL2 lam hLin : ℝ → ℂ) x = ((prolateSchwartz lam) hLin) x := by
      simpa [prolateSchwartzToL2, schwartzToL2] using hWx
    rw [hpx, hWx', hbp_x, hbm_x]
    by_cases hx : x ∈ Set.Icc (-lam) lam
    · simp only [Set.indicator_of_mem hx, RCLike.inner_apply, hLin_W x hx]; ring
    · simp [hx]
  have hp_eq : ⟪prolateWMax lam ⟨ξ, hmax'⟩, betaPlusL2 lam⟫_ℂ = ⟪ξ, betaPlusImageL2 lam hl⟫_ℂ := by
    have hbp0 : ⟪(prolateWMin lam)† (betaPlusWMinDom lam hl), ξ⟫_ℂ -
        ⟪betaPlusL2 lam, prolateWMax lam ⟨ξ, hmax'⟩⟫_ℂ = 0 := by
      have h1 : ⟪(prolateWMin lam)† (betaPlusWMinDom lam hl), ξ⟫_ℂ -
          ⟪((betaPlusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
            (prolateWMin lam)† ⟨ξ, mem_wminAdjoint_of_wmax hmax'⟩⟫_ℂ = 0 := hbp
      rwa [wminAdjoint_eq_wmax ⟨ξ, mem_wminAdjoint_of_wmax hmax'⟩ hmax'] at h1
    rw [wminAdjoint_eq_wmax (betaPlusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl)] at hbp0
    dsimp only [betaPlusWMinDom] at hbp0
    rw [prolateWMax_apply_betaPlusL2 lam hl] at hbp0
    have hconj := congrArg (starRingEnd ℂ) hbp0
    simp only [_root_.map_sub, _root_.map_zero] at hconj
    rw [inner_conj_symm, inner_conj_symm] at hconj
    exact (sub_eq_zero.mp hconj).symm
  have hm_eq : ⟪prolateWMax lam ⟨ξ, hmax'⟩, betaMinusL2 lam⟫_ℂ = ⟪ξ, betaMinusImageL2 lam hl⟫_ℂ := by
    have hbm0 : ⟪(prolateWMin lam)† (betaMinusWMinDom lam hl), ξ⟫_ℂ -
        ⟪betaMinusL2 lam, prolateWMax lam ⟨ξ, hmax'⟩⟫_ℂ = 0 := by
      have h1 : ⟪(prolateWMin lam)† (betaMinusWMinDom lam hl), ξ⟫_ℂ -
          ⟪((betaMinusWMinDom lam hl : (prolateWMin lam)†.domain) : L²),
            (prolateWMin lam)† ⟨ξ, mem_wminAdjoint_of_wmax hmax'⟩⟫_ℂ = 0 := hbm
      rwa [wminAdjoint_eq_wmax ⟨ξ, mem_wminAdjoint_of_wmax hmax'⟩ hmax'] at h1
    rw [wminAdjoint_eq_wmax (betaMinusWMinDom lam hl) (betaMinusL2_mem_WMax lam hl)] at hbm0
    dsimp only [betaMinusWMinDom] at hbm0
    rw [prolateWMax_apply_betaMinusL2 lam hl] at hbm0
    have hconj := congrArg (starRingEnd ℂ) hbm0
    simp only [_root_.map_sub, _root_.map_zero] at hconj
    rw [inner_conj_symm, inner_conj_symm] at hconj
    exact (sub_eq_zero.mp hconj).symm
  have hS_add : schwartzToL2 f = schwartzToL2 g + schwartzToL2 hLin := by
    rw [hf_sub]; exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add g hLin
  have hW_add : prolateSchwartzToL2 lam f =
      prolateSchwartzToL2 lam g + prolateSchwartzToL2 lam hLin := by
    rw [hf_sub]; change ((prolateSchwartz lam (g + hLin)).toLp 2 volume) = _
    rw [(prolateSchwartz lam).map_add g hLin]
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add (prolateSchwartz lam g) (prolateSchwartz lam hLin)
  rw [hS_add, hW_add, inner_add_right, inner_add_right, hvg, hL_lin, hR_lin, hp_eq, hm_eq]

theorem timeProj_mem_WMax {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    prolateTimeProj lam ξ ∈ (prolateWMax lam).domain := by
  have hmax : ξ ∈ (prolateWMax lam).domain := (W_sa_le_W_max lam hl).1 hξ
  rw [prolateWMax_domain_iff_distributional]
  exact ⟨prolateTimeProj lam (prolateWMax lam ⟨ξ, hmax⟩), fun f =>
    timeProj_weak_identity hξ hmax f⟩

theorem prolateWMax_timeProj {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    prolateWMax lam ⟨prolateTimeProj lam ξ, timeProj_mem_WMax hξ⟩ =
      prolateTimeProj lam (W_sa lam hl ⟨ξ, hξ⟩) := by
  have hmax : ξ ∈ (prolateWMax lam).domain := (W_sa_le_W_max lam hl).1 hξ
  have hW_eq : W_sa lam hl ⟨ξ, hξ⟩ = prolateWMax lam ⟨ξ, hmax⟩ :=
    @(W_sa_le_W_max lam hl).2 ⟨ξ, hξ⟩ ⟨ξ, hmax⟩ rfl
  rw [hW_eq]
  exact prolateWMax_apply_of_distributional (timeProj_mem_WMax hξ)
    (fun f => timeProj_weak_identity hξ hmax f)

/-- `P_λ` preserves `(W_sa lam hl).domain`. -/
theorem timeProj_mem_W_sa {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    prolateTimeProj lam ξ ∈ (W_sa lam hl).domain := by
  have hξ_eq := hξ
  rw [mem_W_sa_domain_iff_lagrangeGreen_zero] at hξ_eq
  rcases hξ_eq with ⟨hmax, hbp, _, hbm, _⟩
  have hPmax := timeProj_mem_WMax hξ
  have hPW := prolateWMax_timeProj hξ
  have hW_eq : W_sa lam hl ⟨ξ, hξ⟩ = prolateWMax lam ⟨ξ, hmax⟩ :=
    @(W_sa_le_W_max lam hl).2 ⟨ξ, hξ⟩ ⟨ξ, hmax⟩ rfl
  rw [hW_eq] at hPW
  have hsupp_u : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam → (prolateTimeProj lam ξ : ℝ → ℂ) x = 0 := by
    filter_upwards [prolateTimeProj_coeFn lam ξ] with x hx hnot
    rw [hx, Set.indicator_of_notMem hnot]
  have hsupp_Wu : ∀ᵐ x : ℝ ∂volume, x ∉ Set.Icc (-lam) lam →
      (prolateWMax lam ⟨prolateTimeProj lam ξ, hPmax⟩ : ℝ → ℂ) x = 0 := by
    filter_upwards [prolateTimeProj_coeFn lam (prolateWMax lam ⟨ξ, hmax⟩)] with x hx hnot
    rw [hPW, hx, Set.indicator_of_notMem hnot]
  rw [mem_W_sa_domain_iff_lagrangeGreen_zero]
  refine ⟨hPmax, ?_, ?_, ?_, ?_⟩
  · have hP1 : ⟪prolateWMax lam ⟨prolateTimeProj lam ξ, hPmax⟩, betaPlusL2 lam⟫_ℂ =
        ⟪prolateWMax lam ⟨ξ, hmax⟩, betaPlusL2 lam⟫_ℂ := by
      rw [hPW, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [prolateTimeProj_coeFn lam (prolateWMax lam ⟨ξ, hmax⟩),
        betaPlusL2_coeFn lam] with x hpx hbx
      rw [hpx, hbx]
      by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx]
    have hP2 : ⟪prolateTimeProj lam ξ, prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩⟫_ℂ =
        ⟪ξ, prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩⟫_ℂ := by
      rw [prolateWMax_apply_betaPlusL2 lam hl, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [prolateTimeProj_coeFn lam ξ, betaPlusImageL2_coeFn lam hl] with x hpx hbx
      rw [hpx, hbx]
      by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx]
    have hP1' : ⟪betaPlusL2 lam, prolateWMax lam ⟨prolateTimeProj lam ξ, hPmax⟩⟫_ℂ =
        ⟪betaPlusL2 lam, prolateWMax lam ⟨ξ, hmax⟩⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hP1
    have hP2' : ⟪prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩, prolateTimeProj lam ξ⟫_ℂ =
        ⟪prolateWMax lam ⟨betaPlusL2 lam, betaPlusL2_mem_WMax lam hl⟩, ξ⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hP2
    simp only [lagrangeGreen,
      wminAdjoint_eq_wmax ⟨prolateTimeProj lam ξ, mem_wminAdjoint_of_wmax hPmax⟩ hPmax,
      wminAdjoint_eq_wmax (betaPlusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl)]
    simp only [lagrangeGreen, wminAdjoint_eq_wmax ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩ hmax,
      wminAdjoint_eq_wmax (betaPlusWMinDom lam hl) (betaPlusL2_mem_WMax lam hl)] at hbp
    dsimp only [betaPlusWMinDom] at hbp ⊢
    rw [hP1', hP2']
    exact hbp
  · exact lagrangeGreen_betaPlusHat_of_supported_Icc hl hPmax hsupp_u hsupp_Wu
  · have hP1 : ⟪prolateWMax lam ⟨prolateTimeProj lam ξ, hPmax⟩, betaMinusL2 lam⟫_ℂ =
        ⟪prolateWMax lam ⟨ξ, hmax⟩, betaMinusL2 lam⟫_ℂ := by
      rw [hPW, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [prolateTimeProj_coeFn lam (prolateWMax lam ⟨ξ, hmax⟩),
        betaMinusL2_coeFn lam] with x hpx hbx
      rw [hpx, hbx]
      by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx]
    have hP2 : ⟪prolateTimeProj lam ξ, prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩⟫_ℂ =
        ⟪ξ, prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩⟫_ℂ := by
      rw [prolateWMax_apply_betaMinusL2 lam hl, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [prolateTimeProj_coeFn lam ξ, betaMinusImageL2_coeFn lam hl] with x hpx hbx
      rw [hpx, hbx]
      by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx]
    have hP1' : ⟪betaMinusL2 lam, prolateWMax lam ⟨prolateTimeProj lam ξ, hPmax⟩⟫_ℂ =
        ⟪betaMinusL2 lam, prolateWMax lam ⟨ξ, hmax⟩⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hP1
    have hP2' : ⟪prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩, prolateTimeProj lam ξ⟫_ℂ =
        ⟪prolateWMax lam ⟨betaMinusL2 lam, betaMinusL2_mem_WMax lam hl⟩, ξ⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) hP2
    simp only [lagrangeGreen,
      wminAdjoint_eq_wmax ⟨prolateTimeProj lam ξ, mem_wminAdjoint_of_wmax hPmax⟩ hPmax,
      wminAdjoint_eq_wmax (betaMinusWMinDom lam hl) (betaMinusL2_mem_WMax lam hl)]
    simp only [lagrangeGreen, wminAdjoint_eq_wmax ⟨ξ, mem_wminAdjoint_of_wmax hmax⟩ hmax,
      wminAdjoint_eq_wmax (betaMinusWMinDom lam hl) (betaMinusL2_mem_WMax lam hl)] at hbm
    dsimp only [betaMinusWMinDom] at hbm ⊢
    rw [hP1', hP2']
    exact hbm
  · exact lagrangeGreen_betaMinusHat_of_supported_Icc hl hPmax hsupp_u hsupp_Wu

/-- `W_sa` commutes with `prolateTimeProj lam`. -/
theorem W_sa_timeProj {lam : ℝ} {hl : 0 < lam} (ξ : (W_sa lam hl).domain) :
    W_sa lam hl ⟨prolateTimeProj lam (ξ : L²), timeProj_mem_W_sa ξ.2⟩ =
      prolateTimeProj lam (W_sa lam hl ξ) := by
  have hPmax := timeProj_mem_WMax ξ.2
  have h1 : W_sa lam hl ⟨prolateTimeProj lam (ξ : L²), timeProj_mem_W_sa ξ.2⟩ =
      prolateWMax lam ⟨prolateTimeProj lam (ξ : L²), hPmax⟩ :=
    @(W_sa_le_W_max lam hl).2 _ ⟨prolateTimeProj lam (ξ : L²), hPmax⟩ rfl
  exact h1.trans (prolateWMax_timeProj ξ.2)

private theorem fourierInv_mem_W_sa {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    𝓕⁻ ξ ∈ (W_sa lam hl).domain := by
  have h3 : 𝓕 (𝓕 (𝓕 ξ)) ∈ (W_sa lam hl).domain :=
    fourier_mem_W_sa (fourier_mem_W_sa (fourier_mem_W_sa hξ))
  have hFF : 𝓕 (𝓕 (𝓕 ξ)) = 𝓕⁻ ξ := by
    have h4id : 𝓕 (𝓕 (𝓕 (𝓕 ξ))) = ξ := by
      rw [fourier_fourier_eq_reflect, fourier_fourier_eq_reflect, reflectL2_involutive]
    calc 𝓕 (𝓕 (𝓕 ξ)) = 𝓕⁻ (𝓕 (𝓕 (𝓕 (𝓕 ξ)))) := (FourierTransform.fourierInv_fourier_eq _).symm
      _ = 𝓕⁻ ξ := by rw [h4id]
  rwa [hFF] at h3

private theorem W_sa_fourierInv {lam : ℝ} {hl : 0 < lam} (ξ : (W_sa lam hl).domain) :
    W_sa lam hl ⟨𝓕⁻ (ξ : L²), fourierInv_mem_W_sa ξ.2⟩ = 𝓕⁻ (W_sa lam hl ξ) := by
  have hF : 𝓕 (𝓕⁻ (ξ : L²)) = (ξ : L²) := FourierTransform.fourier_fourierInv_eq _
  have h1 := W_sa_fourier ⟨𝓕⁻ (ξ : L²), fourierInv_mem_W_sa ξ.2⟩
  have hsub : (⟨𝓕 (𝓕⁻ (ξ : L²)), fourier_mem_W_sa (fourierInv_mem_W_sa ξ.2)⟩ : (W_sa lam hl).domain) = ξ :=
    Subtype.ext hF
  rw [hsub] at h1
  have h2 := congrArg (𝓕⁻ : L² → L²) h1
  rw [FourierTransform.fourierInv_fourier_eq] at h2
  exact h2.symm

/-- `P̂_λ = 𝓕 ∘ P_λ ∘ 𝓕⁻¹` preserves `(W_sa lam hl).domain`. -/
theorem bandProj_mem_W_sa {lam : ℝ} {hl : 0 < lam} {ξ : L²}
    (hξ : ξ ∈ (W_sa lam hl).domain) :
    prolateBandProj lam ξ ∈ (W_sa lam hl).domain := by
  change 𝓕 (prolateTimeProj lam (𝓕⁻ ξ)) ∈ (W_sa lam hl).domain
  exact fourier_mem_W_sa (timeProj_mem_W_sa (fourierInv_mem_W_sa hξ))

/-- `W_sa` commutes with `prolateBandProj lam`. -/
theorem W_sa_bandProj {lam : ℝ} {hl : 0 < lam} (ξ : (W_sa lam hl).domain) :
    W_sa lam hl ⟨prolateBandProj lam (ξ : L²), bandProj_mem_W_sa ξ.2⟩ =
      prolateBandProj lam (W_sa lam hl ξ) := by
  unfold prolateBandProj
  calc W_sa lam hl ⟨𝓕 (prolateTimeProj lam (𝓕⁻ (ξ : L²))), bandProj_mem_W_sa ξ.2⟩
      = 𝓕 (W_sa lam hl ⟨prolateTimeProj lam (𝓕⁻ (ξ : L²)), timeProj_mem_W_sa (fourierInv_mem_W_sa ξ.2)⟩) :=
        W_sa_fourier ⟨prolateTimeProj lam (𝓕⁻ (ξ : L²)), timeProj_mem_W_sa (fourierInv_mem_W_sa ξ.2)⟩
    _ = 𝓕 (prolateTimeProj lam (W_sa lam hl ⟨𝓕⁻ (ξ : L²), fourierInv_mem_W_sa ξ.2⟩)) :=
        congrArg (𝓕 : L² → L²) (W_sa_timeProj ⟨𝓕⁻ (ξ : L²), fourierInv_mem_W_sa ξ.2⟩)
    _ = 𝓕 (prolateTimeProj lam (𝓕⁻ (W_sa lam hl ξ))) :=
        congrArg (fun z : L² => 𝓕 (prolateTimeProj lam z)) (W_sa_fourierInv ξ)

/-! ## 4. Connes–Moscovici phase-space positivity and spectral bridge -/

section PhaseSpaceBridge

open scoped LineDeriv

private theorem principalCoeff_complex_temperate (lam : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => (principalCoeff lam x : ℂ)) := by
  unfold principalCoeff
  fun_prop

private theorem potentialCoeff_complex_temperate (lam : ℝ) :
    Function.HasTemperateGrowth (fun x : ℝ => (potentialCoeff lam x : ℂ)) := by
  unfold potentialCoeff
  fun_prop

private theorem schwartzToL2_inner_eq (f g : 𝓢) :
    ⟪schwartzToL2 f, schwartzToL2 g⟫_ℂ = ∫ x : ℝ, star (f x) * g x := by
  change ⟪f.toLp 2 volume, g.toLp 2 volume⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change inner ℂ ((f.toLp 2 volume) x) ((g.toLp 2 volume) x) = _
  rw [hf, hg, RCLike.inner_apply, mul_comm, starRingEnd_apply]

private theorem schwartz_pair_integrable (f g : 𝓢) :
    Integrable (fun x : ℝ => star (f x) * g x) (volume : Measure ℝ) := by
  have h := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (schwartzToL2 f) (schwartzToL2 g)
  refine h.congr ?_
  filter_upwards [f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with x hf hg
  change inner ℂ ((f.toLp 2 volume) x) ((g.toLp 2 volume) x) = _
  rw [hf, hg, RCLike.inner_apply, mul_comm, starRingEnd_apply]

private theorem coord_temperate :
    Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) := by fun_prop

private theorem complex_star_mul_self (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem complex_integral_re {μ : Measure ℝ} {g : ℝ → ℂ} (hg : Integrable g μ) :
    (∫ x : ℝ, g x ∂μ).re = ∫ x : ℝ, (g x).re ∂μ := by
  simpa using (integral_re hg).symm

/-- Exact algebraic equivalence between the Connes–Moscovici phase-space
Hamiltonian `(2π)² phaseHamiltonian x y lam` and the prolate symbol
`(lam² - x²)(2π y)² + (2π lam)² x²`. -/
theorem prolate_symbol_eq_phaseHamiltonian (lam x y : ℝ) :
    (2 * Real.pi) ^ 2 * phaseHamiltonian x y lam =
      principalCoeff lam x * (2 * Real.pi * y) ^ 2 + potentialCoeff lam x := by
  dsimp [phaseHamiltonian, principalCoeff, potentialCoeff]
  ring

private theorem prolate_flux_apply (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolateFlux lam f x = (principalCoeff lam x : ℂ) * deriv (f : ℝ → ℂ) x := by
  dsimp [prolateFlux]
  rw [SchwartzMap.smulLeftCLM_apply_apply (principalCoeff_complex_temperate lam)]
  rfl

private theorem prolate_potential_apply (lam : ℝ) (f : 𝓢) (x : ℝ) :
    prolatePotential lam f x = (potentialCoeff lam x : ℂ) * f x := by
  dsimp [prolatePotential]
  rw [SchwartzMap.smulLeftCLM_apply_apply (potentialCoeff_complex_temperate lam)]
  rfl

private theorem prolate_quadratic_integrable (lam : ℝ) (f : 𝓢) :
    Integrable
      (fun x : ℝ => (((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) +
        ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ)))
      (volume : Measure ℝ) := by
  let df : 𝓢 := SchwartzMap.derivCLM ℂ ℂ f
  have hint_kin : Integrable
      (fun x : ℝ => ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ) := by
    refine (schwartz_pair_integrable df (prolateFlux lam f)).congr (Filter.Eventually.of_forall fun x => ?_)
    have hdf : df x = deriv (f : ℝ → ℂ) x := rfl
    change star (df x) * prolateFlux lam f x = _
    rw [hdf, prolate_flux_apply]
    calc star (deriv (f : ℝ → ℂ) x) * ((principalCoeff lam x : ℂ) * deriv (f : ℝ → ℂ) x)
        = (principalCoeff lam x : ℂ) * (star (deriv (f : ℝ → ℂ) x) * deriv (f : ℝ → ℂ) x) := by ring
      _ = ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  have hint_pot : Integrable
      (fun x : ℝ => ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ) := by
    refine (schwartz_pair_integrable f (prolatePotential lam f)).congr (Filter.Eventually.of_forall fun x => ?_)
    change star (f x) * prolatePotential lam f x = _
    rw [prolate_potential_apply]
    calc star (f x) * ((potentialCoeff lam x : ℂ) * f x)
        = (potentialCoeff lam x : ℂ) * (star (f x) * f x) := by ring
      _ = ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  exact hint_kin.add hint_pot

/-- Integrated-by-parts quadratic form of `prolateSchwartz lam` on the Schwartz core. -/
theorem prolateSchwartz_quadratic_form (lam : ℝ) (f : 𝓢) :
    ⟪schwartzToL2 f, prolateSchwartzToL2 lam f⟫_ℂ =
      ∫ x : ℝ, (((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) +
        ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
  let df : 𝓢 := SchwartzMap.derivCLM ℂ ℂ f
  have hsplit : prolateSchwartzToL2 lam f =
      schwartzToL2 (prolateKinetic lam f) + schwartzToL2 (prolatePotential lam f) := by
    change ((prolateKinetic lam f + prolatePotential lam f).toLp 2 volume) =
      (prolateKinetic lam f).toLp 2 volume + (prolatePotential lam f).toLp 2 volume
    exact (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add _ _
  have hkin : ⟪schwartzToL2 f, schwartzToL2 (prolateKinetic lam f)⟫_ℂ =
      ∫ x : ℝ, ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [schwartzToL2_inner_eq]
    have hpt : (fun x : ℝ => star (f x) * prolateKinetic lam f x) =
        fun x : ℝ => -(star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) := by
      funext x
      simp [prolateKinetic, _root_.neg_apply, ContinuousLinearMap.comp_apply,
        SchwartzMap.derivCLM_apply, mul_neg]
    rw [hpt, integral_neg, prolate_principal_green_identity, neg_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    calc star (deriv (f : ℝ → ℂ) x) * ((principalCoeff lam x : ℂ) * deriv f x)
        = (principalCoeff lam x : ℂ) * (star (deriv (f : ℝ → ℂ) x) * deriv f x) := by ring
      _ = ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  have hpot : ⟪schwartzToL2 f, schwartzToL2 (prolatePotential lam f)⟫_ℂ =
      ∫ x : ℝ, ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    rw [schwartzToL2_inner_eq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change star (f x) * prolatePotential lam f x = _
    rw [prolate_potential_apply]
    calc star (f x) * ((potentialCoeff lam x : ℂ) * f x)
        = (potentialCoeff lam x : ℂ) * (star (f x) * f x) := by ring
      _ = ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  have hint_kin : Integrable
      (fun x : ℝ => ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ) := by
    refine (schwartz_pair_integrable df (prolateFlux lam f)).congr (Filter.Eventually.of_forall fun x => ?_)
    have hdf : df x = deriv (f : ℝ → ℂ) x := rfl
    change star (df x) * prolateFlux lam f x = _
    rw [hdf, prolate_flux_apply]
    calc star (deriv (f : ℝ → ℂ) x) * ((principalCoeff lam x : ℂ) * deriv (f : ℝ → ℂ) x)
        = (principalCoeff lam x : ℂ) * (star (deriv (f : ℝ → ℂ) x) * deriv (f : ℝ → ℂ) x) := by ring
      _ = ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  have hint_pot : Integrable
      (fun x : ℝ => ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ))
      (volume : Measure ℝ) := by
    refine (schwartz_pair_integrable f (prolatePotential lam f)).congr (Filter.Eventually.of_forall fun x => ?_)
    change star (f x) * prolatePotential lam f x = _
    rw [prolate_potential_apply]
    calc star (f x) * ((potentialCoeff lam x : ℂ) * f x)
        = (potentialCoeff lam x : ℂ) * (star (f x) * f x) := by ring
      _ = ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
          rw [complex_star_mul_self]
  rw [hsplit, inner_add_right, hkin, hpot, ← integral_add hint_kin hint_pot]

/-- Real quadratic form formula for `prolateSchwartz lam`. -/
theorem prolateSchwartz_quadratic_form_re (lam : ℝ) (f : 𝓢) :
    (⟪schwartzToL2 f, prolateSchwartzToL2 lam f⟫_ℂ).re =
      ∫ x : ℝ, (principalCoeff lam x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 +
        potentialCoeff lam x * ‖f x‖ ^ 2) := by
  rw [prolateSchwartz_quadratic_form, complex_integral_re (prolate_quadratic_integrable lam f)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [-Complex.ofReal_pow, Complex.add_re, Complex.mul_re]

/-- Plancherel-transformed phase-space energy identity linking the Schwartz
quadratic form with `lam² ∫ (2π y)² |f̂(y)|² + (2π lam)² ∫ x² |f(x)|² - ∫ x² |f'(x)|²`. -/
theorem prolateSchwartz_symbol_energy_identity (lam : ℝ) (f : 𝓢) :
    (⟪schwartzToL2 f, prolateSchwartzToL2 lam f⟫_ℂ).re =
      lam ^ 2 * (∫ y : ℝ, (2 * Real.pi * y) ^ 2 * ‖(𝓕 f) y‖ ^ 2) +
        (2 * Real.pi * lam) ^ 2 * (∫ x : ℝ, x ^ 2 * ‖f x‖ ^ 2) -
        ∫ x : ℝ, x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
  let df : 𝓢 := SchwartzMap.derivCLM ℂ ℂ f
  let xf : 𝓢 := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) f
  let xdf : 𝓢 := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) df
  have hdf_eq : ∀ x : ℝ, df x = deriv (f : ℝ → ℂ) x := fun _ => rfl
  have hxf_eq : ∀ x : ℝ, ‖xf x‖ ^ 2 = x ^ 2 * ‖f x‖ ^ 2 := by
    intro x
    have hx : xf x = (x : ℂ) * f x := by
      dsimp [xf]
      rw [SchwartzMap.smulLeftCLM_apply_apply coord_temperate, smul_eq_mul]
    rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hxdf_eq : ∀ x : ℝ, ‖xdf x‖ ^ 2 = x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
    intro x
    have hx : xdf x = (x : ℂ) * deriv (f : ℝ → ℂ) x := by
      dsimp [xdf]
      rw [SchwartzMap.smulLeftCLM_apply_apply coord_temperate, smul_eq_mul, hdf_eq]
    rw [hx, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_int : ∀ g : 𝓢, Integrable (fun x : ℝ => ‖g x‖ ^ 2) (volume : Measure ℝ) := by
    intro g
    have hint := (schwartz_pair_integrable g g).re
    refine hint.congr (Filter.Eventually.of_forall fun x => ?_)
    change (star (g x) * g x).re = ‖g x‖ ^ 2
    rw [complex_star_mul_self, Complex.ofReal_re]
  have h_plancherel :
      ∫ x : ℝ, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 =
        ∫ y : ℝ, (2 * Real.pi * y) ^ 2 * ‖(𝓕 f) y‖ ^ 2 := by
    have hL2 : ⟪schwartzToL2 df, schwartzToL2 df⟫_ℂ =
        ⟪schwartzToL2 (𝓕 df), schwartzToL2 (𝓕 df)⟫_ℂ := by
      calc ⟪schwartzToL2 df, schwartzToL2 df⟫_ℂ
          = ⟪𝓕 (schwartzToL2 df), 𝓕 (schwartzToL2 df)⟫_ℂ :=
            (MeasureTheory.Lp.inner_fourier_eq _ _).symm
        _ = ⟪schwartzToL2 (𝓕 df), schwartzToL2 (𝓕 df)⟫_ℂ := by
            change ⟪𝓕 (df.toLp 2 volume), 𝓕 (df.toLp 2 volume)⟫_ℂ =
              ⟪(𝓕 df).toLp 2 volume, (𝓕 df).toLp 2 volume⟫_ℂ
            rw [SchwartzMap.toLp_fourier_eq]
    have hFdf : 𝓕 df =
        (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => (x : ℂ)) (𝓕 f) := by
      have hline : df = ∂_{(1 : ℝ)} f := by
        ext x
        rw [hdf_eq, SchwartzMap.lineDerivOp_apply_eq_fderiv, (f.hasDerivAt x).hasFDerivAt.fderiv]
        simp
      rw [hline, SchwartzMap.fourier_lineDerivOp_eq f (1 : ℝ)]
      ext y
      have ht : (inner ℝ · (1 : ℝ)).HasTemperateGrowth := by fun_prop
      simp only [_root_.smul_apply]
      rw [SchwartzMap.smulLeftCLM_apply_apply ht, SchwartzMap.smulLeftCLM_apply_apply coord_temperate]
      simp [smul_eq_mul]
    have hre := congrArg Complex.re hL2
    rw [schwartzToL2_inner_eq, schwartzToL2_inner_eq] at hre
    have hint1 : Integrable (fun x : ℝ => star (df x) * df x) (volume : Measure ℝ) :=
      schwartz_pair_integrable df df
    have hLHS : (∫ x : ℝ, star (df x) * df x).re = ∫ x : ℝ, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 := by
      rw [complex_integral_re hint1]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [complex_star_mul_self, Complex.ofReal_re, hdf_eq]
    have hptF : (fun y : ℝ => star ((𝓕 df) y) * (𝓕 df) y) =
        fun y : ℝ => (((2 * Real.pi * y) ^ 2 * ‖(𝓕 f) y‖ ^ 2 : ℝ) : ℂ) := by
      funext y
      rw [complex_star_mul_self, hFdf]
      simp only [_root_.smul_apply, smul_eq_mul]
      rw [SchwartzMap.smulLeftCLM_apply_apply coord_temperate]
      simp only [smul_eq_mul]
      have hn : ‖(2 * Real.pi * Complex.I) * ((y : ℂ) * (𝓕 f) y)‖ ^ 2 =
          (2 * Real.pi * y) ^ 2 * ‖(𝓕 f) y‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [hn]
    have hint2 : Integrable (fun y : ℝ => star ((𝓕 df) y) * (𝓕 df) y) (volume : Measure ℝ) :=
      schwartz_pair_integrable (𝓕 df) (𝓕 df)
    have hRHS : (∫ y : ℝ, star ((𝓕 df) y) * (𝓕 df) y).re =
        ∫ y : ℝ, (2 * Real.pi * y) ^ 2 * ‖(𝓕 f) y‖ ^ 2 := by
      rw [complex_integral_re hint2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [congrFun hptF y, Complex.ofReal_re]
    exact hLHS.symm.trans (hre.trans hRHS)
  rw [prolateSchwartz_quadratic_form_re, ← h_plancherel]
  have h1 : Integrable (fun x : ℝ => lam ^ 2 * ‖df x‖ ^ 2) (volume : Measure ℝ) :=
    (hnorm_int df).const_mul _
  have h2 : Integrable (fun x : ℝ => (2 * Real.pi * lam) ^ 2 * ‖xf x‖ ^ 2) (volume : Measure ℝ) :=
    (hnorm_int xf).const_mul _
  have h3 : Integrable (fun x : ℝ => ‖xdf x‖ ^ 2) (volume : Measure ℝ) := hnorm_int xdf
  have h12 : Integrable (fun x : ℝ => lam ^ 2 * ‖df x‖ ^ 2 + (2 * Real.pi * lam) ^ 2 * ‖xf x‖ ^ 2)
      (volume : Measure ℝ) := h1.add h2
  have hpt : (fun x : ℝ => principalCoeff lam x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 +
      potentialCoeff lam x * ‖f x‖ ^ 2) =
      fun x : ℝ => (lam ^ 2 * ‖df x‖ ^ 2 + (2 * Real.pi * lam) ^ 2 * ‖xf x‖ ^ 2) - ‖xdf x‖ ^ 2 := by
    funext x
    rw [hdf_eq, hxf_eq, hxdf_eq]
    dsimp [principalCoeff, potentialCoeff]
    ring
  rw [hpt, integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul]
  have h2_eq : ∫ x : ℝ, ‖xf x‖ ^ 2 = ∫ x : ℝ, x ^ 2 * ‖f x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall hxf_eq)
  have h3_eq : ∫ x : ℝ, ‖xdf x‖ ^ 2 = ∫ x : ℝ, x ^ 2 * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall hxdf_eq)
  have hdf_norm : ∫ x : ℝ, ‖df x‖ ^ 2 = ∫ x : ℝ, ‖deriv (f : ℝ → ℂ) x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; rw [hdf_eq])
  rw [hdf_norm, h2_eq, h3_eq]

/-- Every Schwartz vector belongs to the domain of the canonical extension `W_sa`. -/
theorem schwartz_mem_W_sa {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    schwartzToL2 f ∈ (W_sa lam hl).domain := by
  have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  exact (W_min_le_W_sa lam hl).1 ((prolateCore_le_WMin lam).1 hdom)

/-- `W_sa` agrees with `prolateSchwartzToL2 lam` on the Schwartz core. -/
theorem W_sa_schwartz {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    W_sa lam hl ⟨schwartzToL2 f, schwartz_mem_W_sa f⟩ = prolateSchwartzToL2 lam f := by
  have hdom : schwartzToL2 f ∈ (prolateCore lam).domain := by
    rw [prolateCore_domain_eq]; exact LinearMap.mem_range.mpr ⟨f, rfl⟩
  have hmin : schwartzToL2 f ∈ (prolateWMin lam).domain :=
    (prolateCore_le_WMin lam).1 hdom
  calc W_sa lam hl ⟨schwartzToL2 f, schwartz_mem_W_sa f⟩
      = prolateWMin lam ⟨schwartzToL2 f, hmin⟩ :=
        (@(W_min_le_W_sa lam hl).2 ⟨schwartzToL2 f, hmin⟩ ⟨schwartzToL2 f, schwartz_mem_W_sa f⟩ rfl).symm
    _ = prolateCore lam ⟨schwartzToL2 f, hdom⟩ :=
        (@(prolateCore_le_WMin lam).2 ⟨schwartzToL2 f, hdom⟩ ⟨schwartzToL2 f, hmin⟩ rfl).symm
    _ = prolateSchwartzToL2 lam f := prolateCore_apply lam f hdom

/-- Time-localized Schwartz vectors belong to `(W_sa lam hl).domain`. -/
theorem timeProj_schwartz_mem_W_sa {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    prolateTimeProj lam (schwartzToL2 f) ∈ (W_sa lam hl).domain :=
  timeProj_mem_W_sa (schwartz_mem_W_sa f)

/-- Band-limited Schwartz vectors belong to `(W_sa lam hl).domain`. -/
theorem bandProj_schwartz_mem_W_sa {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    prolateBandProj lam (schwartzToL2 f) ∈ (W_sa lam hl).domain :=
  bandProj_mem_W_sa (schwartz_mem_W_sa f)

private theorem inner_prolateTimeProj (lam : ℝ) (u v : L²) :
    ⟪prolateTimeProj lam u, prolateTimeProj lam v⟫_ℂ =
      ∫ x in Set.Icc (-lam) lam, ⟪(u : ℝ → ℂ) x, (v : ℝ → ℂ) x⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def, ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [prolateTimeProj_coeFn lam u, prolateTimeProj_coeFn lam v] with x hu hv
  rw [hu, hv]
  by_cases hx : x ∈ Set.Icc (-lam) lam <;> simp [hx]

/-- **Connes–Moscovici Phase-Space Positivity (Time-Limited Region `|x| ≤ λ`):**
For every Schwartz function `f`, the time-truncated vector `P_λ f` lies in `(W_sa lam hl).domain`
and satisfies `0 ≤ Re ⟪P_λ f, W_sa (P_λ f)⟫`, since every point of `[-λ, λ]` lies inside the
nonnegative region `phaseHamiltonian x 0 lam ≥ 0` and the endpoint horizon flux `(λ² - x²) f'(x)`
vanishes at `x = ±λ`. -/
theorem W_sa_timeProj_schwartz_nonneg {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    0 ≤ (⟪prolateTimeProj lam (schwartzToL2 f),
      W_sa lam hl ⟨prolateTimeProj lam (schwartzToL2 f), timeProj_schwartz_mem_W_sa f⟩⟫_ℂ).re := by
  rw [W_sa_timeProj ⟨schwartzToL2 f, schwartz_mem_W_sa f⟩, W_sa_schwartz f, inner_prolateTimeProj]
  have hinner_eq :
      (∫ x in Set.Icc (-lam) lam,
          ⟪(schwartzToL2 f : ℝ → ℂ) x, (prolateSchwartzToL2 lam f : ℝ → ℂ) x⟫_ℂ) =
        ∫ x in Set.Icc (-lam) lam, star (f x) * prolateSchwartz lam f x := by
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [f.coeFn_toLp 2 volume, (prolateSchwartz lam f).coeFn_toLp 2 volume] with x hf hWf _
    have hf' : (schwartzToL2 f : ℝ → ℂ) x = f x := hf
    have hWf' : (prolateSchwartzToL2 lam f : ℝ → ℂ) x = prolateSchwartz lam f x := hWf
    rw [hf', hWf', RCLike.inner_apply, mul_comm, starRingEnd_apply]
  rw [hinner_eq]
  let F : ℝ → ℂ := fun x => star (f x) * prolateFlux lam f x
  have hF_deriv : ∀ x : ℝ, HasDerivAt F
      (star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x +
        star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) x := by
    intro x
    have hdf := ((f.smooth'.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt.star
    have hfl := (((prolateFlux lam f).smooth'.contDiffAt (x := x)).differentiableAt (by norm_num)).hasDerivAt
    exact hdf.mul hfl
  have hF_cont : Continuous (fun x : ℝ =>
      star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x +
        star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) := by
    have h1 : Continuous (fun x : ℝ => deriv (f : ℝ → ℂ) x) :=
      ((contDiff_infty_iff_deriv.mp f.smooth').2).continuous
    have h2 : Continuous (fun x : ℝ => deriv (prolateFlux lam f : ℝ → ℂ) x) :=
      ((contDiff_infty_iff_deriv.mp (prolateFlux lam f).smooth').2).continuous
    exact (h1.star.mul (prolateFlux lam f).continuous).add (f.continuous.star.mul h2)
  have hFTC :
      ∫ x in (-lam)..lam,
        (star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x +
          star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) = F lam - F (-lam) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF_deriv x)
      (hF_cont.intervalIntegrable (-lam) lam)
  have hF_zero_P : F lam = 0 := by
    dsimp [F, prolateFlux]
    rw [SchwartzMap.smulLeftCLM_apply_apply (principalCoeff_complex_temperate lam)]
    simp [principalCoeff]
  have hF_zero_M : F (-lam) = 0 := by
    dsimp [F, prolateFlux]
    rw [SchwartzMap.smulLeftCLM_apply_apply (principalCoeff_complex_temperate lam)]
    simp [principalCoeff]
  have hIcc_zero :
      ∫ x in Set.Icc (-lam) lam,
        (star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x +
          star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) = 0 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc (μ := volume),
      ← intervalIntegral.integral_of_le (by linarith : -lam ≤ lam), hFTC, hF_zero_P, hF_zero_M, sub_zero]
  have h1_cont : Continuous (fun x : ℝ => star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x) :=
    ((contDiff_infty_iff_deriv.mp f.smooth').2).continuous.star.mul (prolateFlux lam f).continuous
  have h2_cont : Continuous (fun x : ℝ => star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) :=
    f.continuous.star.mul ((contDiff_infty_iff_deriv.mp (prolateFlux lam f).smooth').2).continuous
  have hIcc_split :
      ∫ x in Set.Icc (-lam) lam, star (f x) * (-deriv (prolateFlux lam f : ℝ → ℂ) x) =
        ∫ x in Set.Icc (-lam) lam, star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x := by
    have hadd := MeasureTheory.integral_add
      (h1_cont.integrableOn_Icc (a := -lam) (b := lam) (μ := volume))
      (h2_cont.integrableOn_Icc (a := -lam) (b := lam) (μ := volume))
    rw [hIcc_zero] at hadd
    have hpt : (fun x : ℝ => star (f x) * (-deriv (prolateFlux lam f : ℝ → ℂ) x)) =
        fun x : ℝ => -(star (f x) * deriv (prolateFlux lam f : ℝ → ℂ) x) := by
      funext x; ring
    rw [hpt, MeasureTheory.integral_neg]
    exact eq_of_sub_eq_zero (by rw [sub_eq_add_neg, ← neg_add, add_comm, ← hadd, neg_zero])
  have hp1_cont : Continuous (fun x : ℝ => ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (by unfold principalCoeff; fun_prop)).mul
      (Complex.continuous_ofReal.comp (((contDiff_infty_iff_deriv.mp f.smooth').2).continuous.norm.pow 2))
  have hp2_cont : Continuous (fun x : ℝ => ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop)).mul
      (Complex.continuous_ofReal.comp (f.continuous.norm.pow 2))
  have hW_int :
      ∫ x in Set.Icc (-lam) lam, star (f x) * prolateSchwartz lam f x =
        ∫ x in Set.Icc (-lam) lam,
          (((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) +
            ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
    have hpt1 : (fun x : ℝ => star (f x) * prolateSchwartz lam f x) =
        fun x : ℝ => star (f x) * (-deriv (prolateFlux lam f : ℝ → ℂ) x) +
          star (f x) * ((potentialCoeff lam x : ℂ) * f x) := by
      funext x; rw [prolateSchwartz_apply_flux]; ring
    have hneg_cont : Continuous (fun x : ℝ => star (f x) * (-deriv (prolateFlux lam f : ℝ → ℂ) x)) :=
      f.continuous.star.mul ((contDiff_infty_iff_deriv.mp (prolateFlux lam f).smooth').2).continuous.neg
    have hpot_cont : Continuous (fun x : ℝ => star (f x) * ((potentialCoeff lam x : ℂ) * f x)) :=
      f.continuous.star.mul ((Complex.continuous_ofReal.comp (by unfold potentialCoeff; fun_prop)).mul f.continuous)
    rw [hpt1, MeasureTheory.integral_add hneg_cont.integrableOn_Icc hpot_cont.integrableOn_Icc, hIcc_split]
    have hp1 : ∫ x in Set.Icc (-lam) lam, star (deriv (f : ℝ → ℂ) x) * prolateFlux lam f x =
        ∫ x in Set.Icc (-lam) lam,
          ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun x _ => ?_)
      rw [prolate_flux_apply]
      calc star (deriv (f : ℝ → ℂ) x) * ((principalCoeff lam x : ℂ) * deriv (f : ℝ → ℂ) x)
          = (principalCoeff lam x : ℂ) * (star (deriv (f : ℝ → ℂ) x) * deriv (f : ℝ → ℂ) x) := by ring
        _ = ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [complex_star_mul_self]
    have hp2 : ∫ x in Set.Icc (-lam) lam, star (f x) * ((potentialCoeff lam x : ℂ) * f x) =
        ∫ x in Set.Icc (-lam) lam,
          ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
      refine MeasureTheory.setIntegral_congr_ae measurableSet_Icc (Filter.Eventually.of_forall fun x _ => ?_)
      calc star (f x) * ((potentialCoeff lam x : ℂ) * f x)
          = (potentialCoeff lam x : ℂ) * (star (f x) * f x) := by ring
        _ = ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
            rw [complex_star_mul_self]
    rw [hp1, hp2, ← MeasureTheory.integral_add hp1_cont.integrableOn_Icc hp2_cont.integrableOn_Icc]
  have hint_sum : IntegrableOn
      (fun x : ℝ => ((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) +
        ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ))
      (Set.Icc (-lam) lam) volume :=
    (hp1_cont.add hp2_cont).integrableOn_Icc
  rw [hW_int, complex_integral_re hint_sum]
  have hre_pt : (fun x : ℝ =>
      (((principalCoeff lam x : ℝ) : ℂ) * ((‖deriv (f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) +
        ((potentialCoeff lam x : ℝ) : ℂ) * ((‖f x‖ ^ 2 : ℝ) : ℂ)).re) =
      fun x : ℝ => principalCoeff lam x * ‖deriv (f : ℝ → ℂ) x‖ ^ 2 + potentialCoeff lam x * ‖f x‖ ^ 2 := by
    funext x
    simp [-Complex.ofReal_pow, Complex.add_re, Complex.mul_re]
  rw [hre_pt]
  refine MeasureTheory.setIntegral_nonneg measurableSet_Icc fun x hx => ?_
  have hx2 : x ^ 2 ≤ lam ^ 2 := sq_le_sq' hx.1 hx.2
  have hprinc : 0 ≤ principalCoeff lam x := by unfold principalCoeff; linarith
  have hpot : 0 ≤ potentialCoeff lam x := by
    have hH := hamiltonian_nonneg x 0 lam (Or.inl hx2)
    rw [prolate_symbol_eq_phaseHamiltonian lam x 0] at hH
    simpa using hH
  exact add_nonneg (mul_nonneg hprinc (sq_nonneg _)) (mul_nonneg hpot (sq_nonneg _))

/-- **Connes–Moscovici Phase-Space Positivity (Band-Limited Region `|y| ≤ λ`):**
For every Schwartz function `f`, the band-limited vector `P̂_λ f = 𝓕 P_λ 𝓕⁻¹ f` lies in
`(W_sa lam hl).domain` and satisfies `0 ≤ Re ⟪P̂_λ f, W_sa (P̂_λ f)⟫`. -/
theorem W_sa_bandProj_schwartz_nonneg {lam : ℝ} {hl : 0 < lam} (f : 𝓢) :
    0 ≤ (⟪prolateBandProj lam (schwartzToL2 f),
      W_sa lam hl ⟨prolateBandProj lam (schwartzToL2 f), bandProj_schwartz_mem_W_sa f⟩⟫_ℂ).re := by
  have hinv : 𝓕⁻ (schwartzToL2 f) = schwartzToL2 (𝓕⁻ f) := by
    change 𝓕⁻ (f.toLp 2 volume) = (𝓕⁻ f).toLp 2 volume
    exact SchwartzMap.toLp_fourierInv_eq f
  have hBP : prolateBandProj lam (schwartzToL2 f) =
      𝓕 (prolateTimeProj lam (schwartzToL2 (𝓕⁻ f))) := by
    unfold prolateBandProj
    rw [hinv]
  have hdomT : prolateTimeProj lam (schwartzToL2 (𝓕⁻ f)) ∈ (W_sa lam hl).domain :=
    timeProj_schwartz_mem_W_sa (𝓕⁻ f)
  have hW : W_sa lam hl ⟨prolateBandProj lam (schwartzToL2 f), bandProj_schwartz_mem_W_sa f⟩ =
      𝓕 (W_sa lam hl ⟨prolateTimeProj lam (schwartzToL2 (𝓕⁻ f)), hdomT⟩) := by
    have hsub : (⟨prolateBandProj lam (schwartzToL2 f), bandProj_schwartz_mem_W_sa f⟩ : (W_sa lam hl).domain) =
        ⟨𝓕 (prolateTimeProj lam (schwartzToL2 (𝓕⁻ f))), fourier_mem_W_sa hdomT⟩ :=
      Subtype.ext hBP
    rw [hsub]
    exact W_sa_fourier ⟨prolateTimeProj lam (schwartzToL2 (𝓕⁻ f)), hdomT⟩
  rw [hW, hBP, MeasureTheory.Lp.inner_fourier_eq]
  exact W_sa_timeProj_schwartz_nonneg (𝓕⁻ f)

private theorem prolateTimeProj_smul (lam : ℝ) (c : ℂ) (u : L²) :
    prolateTimeProj lam (c • u) = c • prolateTimeProj lam u := by
  apply MeasureTheory.Lp.ext
  filter_upwards [prolateTimeProj_coeFn lam (c • u), prolateTimeProj_coeFn lam u,
    MeasureTheory.Lp.coeFn_smul c u, MeasureTheory.Lp.coeFn_smul c (prolateTimeProj lam u)] with x h1 h2 h3 h4
  rw [h1, h4]
  dsimp only [Pi.smul_apply]
  rw [h2]
  by_cases hx : x ∈ Set.Icc (-lam) lam
  · simp [hx, h3]
  · simp [hx]

private theorem prolateBandProj_smul (lam : ℝ) (c : ℂ) (u : L²) :
    prolateBandProj lam (c • u) = c • prolateBandProj lam u := by
  have hinv : 𝓕⁻ (c • u) = c • 𝓕⁻ u := by
    have hF : 𝓕 (c • 𝓕⁻ u) = c • u := by
      rw [FourierSMul.fourier_smul, FourierTransform.fourier_fourierInv_eq]
    have hF' := congrArg (𝓕⁻ : L² → L²) hF
    rw [FourierTransform.fourierInv_fourier_eq] at hF'
    exact hF'.symm
  unfold prolateBandProj
  rw [hinv, prolateTimeProj_smul, FourierSMul.fourier_smul]

/-- Every eigenspace of `W_sa` is invariant under the unitary Fourier transform `𝓕`,
parity reflection `R`, time-limiting `P_λ`, and band-limiting `P̂_λ`. -/
theorem prolate_eigenspace_invariance {lam : ℝ} {hl : 0 < lam} {μ : ℂ}
    {ξ : (W_sa lam hl).domain} (hμ : W_sa lam hl ξ = μ • (ξ : L²)) :
    W_sa lam hl ⟨𝓕 (ξ : L²), fourier_mem_W_sa ξ.2⟩ = μ • 𝓕 (ξ : L²) ∧
    W_sa lam hl ⟨reflectL2 (ξ : L²), reflectL2_mem_W_sa ξ.2⟩ = μ • reflectL2 (ξ : L²) ∧
    W_sa lam hl ⟨prolateTimeProj lam (ξ : L²), timeProj_mem_W_sa ξ.2⟩ =
      μ • prolateTimeProj lam (ξ : L²) ∧
    W_sa lam hl ⟨prolateBandProj lam (ξ : L²), bandProj_mem_W_sa ξ.2⟩ =
      μ • prolateBandProj lam (ξ : L²) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [W_sa_fourier ξ, hμ, FourierSMul.fourier_smul]
  · rw [W_sa_reflect ξ, hμ]
    exact (reflectL2 : L² →ₗ[ℂ] L²).map_smul _ _
  · rw [W_sa_timeProj ξ, hμ, prolateTimeProj_smul]
  · rw [W_sa_bandProj ξ, hμ, prolateBandProj_smul]

/-- Every eigenvalue of the canonical self-adjoint extension `W_sa` is real. -/
theorem W_sa_real_eigenvalue {lam : ℝ} {hl : 0 < lam} {μ : ℂ}
    {ξ : (W_sa lam hl).domain} (hne : (ξ : L²) ≠ 0) (hμ : W_sa lam hl ξ = μ • (ξ : L²)) :
    μ.im = 0 := by
  have hle : W_sa lam hl ≤ (W_sa lam hl)† := le_of_eq (W_sa_isSelfAdjoint lam hl).symm
  have hd : HasDenseDomain (W_sa lam hl) :=
    (prolateWMin_hasDenseDomain lam).mono (W_min_le_W_sa lam hl).1
  have hfa := adjoint_isFormalAdjoint (T := W_sa lam hl) hd ⟨(ξ : L²), hle.1 ξ.2⟩ ξ
  have hsym : ⟪W_sa lam hl ξ, (ξ : L²)⟫_ℂ = ⟪(ξ : L²), W_sa lam hl ξ⟫_ℂ := by
    rw [← @hle.2 ξ ⟨(ξ : L²), hle.1 ξ.2⟩ rfl] at hfa
    exact hfa
  rw [hμ, inner_smul_left, inner_smul_right] at hsym
  have hnorm2 : ⟪(ξ : L²), (ξ : L²)⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hne
  have hmul : (starRingEnd ℂ μ - μ) * ⟪(ξ : L²), (ξ : L²)⟫_ℂ = 0 := by
    calc (starRingEnd ℂ μ - μ) * ⟪(ξ : L²), (ξ : L²)⟫_ℂ
        = starRingEnd ℂ μ * ⟪(ξ : L²), (ξ : L²)⟫_ℂ - μ * ⟪(ξ : L²), (ξ : L²)⟫_ℂ := by ring
      _ = 0 := sub_eq_zero.mpr hsym
  have hconj : starRingEnd ℂ μ = μ := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hnorm2)
  exact Complex.conj_eq_iff_im.mp hconj

end PhaseSpaceBridge

end InfoGeometry.Canonical.ProlateCanonicalExtension
