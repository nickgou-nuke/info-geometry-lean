/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
import InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
import InfoGeometry.Canonical.ProlateBoundaryDarbouxModel
import InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

set_option autoImplicit false

/-!
# Lagrange–Green Boundary Form and Self-Adjoint Extension Rigidity for Unbounded Symmetric Operators

Owner: `InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary`.
Reused owners:
* `InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar`
  (`HasDenseDomain`, `IsSymmetric`, `IsUnbounded`, `isClosed_iff_adjoint_adjoint_eq`)
* `InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity`
  (`IsIsotropic`, `IsLagrangian`, `orthogonal`, `unique_lagrangian_containing`)
* `InfoGeometry.Canonical.ProlateBoundaryDarbouxModel`
  (`prolateSesquiOmega`, `L0_prolate`, `prolate_unique_sesqui_lagrangian`)

For any densely defined symmetric operator `T : H →ₗ.[ℂ] H` on a complex Hilbert space `H`:

1. **Lagrange–Green boundary form:**
   `lagrangeGreen T x y := ⟪T† x, (y : H)⟫_ℂ - ⟪(x : H), T† y⟫_ℂ` on `T†.domain`
   is skew-Hermitian (`lagrangeGreen_skewHermitian`) and vanishes whenever either argument
   lies in `T.domain`.
2. **Boundary quotient space `BoundarySpace T`:**
   defined as `T†.domain ⧸ domInAdjoint T`, to which `lagrangeGreen` descends as
   a sesquilinear skew-Hermitian form `boundaryForm`.
3. **Closed-operator nondegeneracy:** when `T.IsClosed`, `boundaryForm` is nondegenerate
   (`boundaryForm_nondeg`), via `T†† = T`. Consequently, its real part `boundaryRealForm`
   is an injective `ℝ`-linear map into `Module.Dual ℝ (BoundarySpace T)`.
4. **Extension-to-Lagrangian correspondence:** for every extension `T ≤ S` with `IsSelfAdjoint S`,
   we have `S ≤ T†` automatically, and `extensionBoundarySubmodule T S` is
   `boundaryRealForm`-Lagrangian (`isLagrangian_extensionBoundarySubmodule`). Two extensions
   between `T` and `T†` with the same boundary submodule are equal as `LinearPMap`s
   (`eq_of_extensionBoundarySubmodule_eq`).
5. **Finite-dimensional boundary rigidity & `(4, 4)` Prolate bridge:**
   if `BoundarySpace T` is finite-dimensional and `L₀` is a half-dimensional
   `boundaryRealForm`-isotropic `ℂ`-submodule, then every self-adjoint extension `S` of `T`
   containing `L₀` is unique (`unique_selfAdjoint_extension_of_isotropic_half_dim`).
   In particular, any closed symmetric `T` whose boundary space admits a sesquilinear
   isomorphism to `(Fin 8 → ℂ, prolateSesquiOmega)` has a unique self-adjoint extension
   containing the image of `L0_prolate` (`unique_selfAdjoint_extension_of_prolate_iso`).
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary

open scoped InnerProductSpace ComplexConjugate
open LinearPMap Submodule
open InfoGeometry.OperatorAlgebra.LinearPMapClosureAndPolar
open InfoGeometry.Canonical.FiniteDimensionalLagrangianRigidity
open InfoGeometry.Canonical.ProlateBoundaryDarbouxModel

section LagrangeGreen

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- If `T ≤ S` and `T` is densely defined, then `S` is densely defined and `S† ≤ T†`. -/
theorem adjoint_antitone_of_le {T S : H →ₗ.[ℂ] H} (hd : HasDenseDomain T) (hle : T ≤ S) :
    S† ≤ T† := by
  have hle_dom : S†.domain ≤ T†.domain := by
    intro x hx
    refine mem_adjoint_domain_of_exists x ⟨S† ⟨x, hx⟩, fun y => ?_⟩
    have hyS : (y : H) ∈ S.domain := hle.1 y.2
    have hfa := adjoint_isFormalAdjoint (hd.mono hle.1) ⟨x, hx⟩ ⟨y, hyS⟩
    have hTy : S ⟨y, hyS⟩ = T y := (@hle.2 y ⟨y, hyS⟩ rfl).symm
    simpa [hTy] using hfa
  refine ⟨hle_dom, fun {x} {y} hxy => ?_⟩
  refine (adjoint_apply_eq hd y fun z => ?_).symm
  have hzS : (z : H) ∈ S.domain := hle.1 z.2
  have hfa := adjoint_isFormalAdjoint (hd.mono hle.1) x ⟨z, hzS⟩
  have hTz : S ⟨z, hzS⟩ = T z := (@hle.2 z ⟨z, hzS⟩ rfl).symm
  change ⟪S† x, (z : H)⟫_ℂ = ⟪(y : H), T z⟫_ℂ
  rw [← hxy, ← hTz]
  exact hfa

/-- Any self-adjoint extension `S` of a densely defined `T` satisfies `S ≤ T†`. -/
theorem le_adjoint_of_le_of_isSelfAdjoint {T S : H →ₗ.[ℂ] H}
    (hd : HasDenseDomain T) (hle : T ≤ S) (hsa : IsSelfAdjoint S) :
    S ≤ T† := by
  have hadj : S† ≤ T† := adjoint_antitone_of_le hd hle
  rwa [show S† = S from hsa] at hadj

/-- The Lagrange–Green boundary form on `T†.domain`:
`Ω(x, y) = ⟪T† x, y⟫ - ⟪x, T† y⟫`. -/
def lagrangeGreen (T : H →ₗ.[ℂ] H) (x y : T†.domain) : ℂ :=
  ⟪T† x, (y : H)⟫_ℂ - ⟪(x : H), T† y⟫_ℂ

/-- Skew-Hermitian symmetry of the Lagrange–Green form: `Ω(x, y) = -conj(Ω(y, x))`. -/
theorem lagrangeGreen_skewHermitian (T : H →ₗ.[ℂ] H) (x y : T†.domain) :
    lagrangeGreen T x y = -starRingEnd ℂ (lagrangeGreen T y x) := by
  simp only [lagrangeGreen, _root_.map_sub, inner_conj_symm]
  ring

theorem lagrangeGreen_add_left (T : H →ₗ.[ℂ] H) (x₁ x₂ y : T†.domain) :
    lagrangeGreen T (x₁ + x₂) y = lagrangeGreen T x₁ y + lagrangeGreen T x₂ y := by
  simp only [lagrangeGreen, LinearPMap.map_add, Submodule.coe_add, inner_add_left]
  ring

theorem lagrangeGreen_add_right (T : H →ₗ.[ℂ] H) (x y₁ y₂ : T†.domain) :
    lagrangeGreen T x (y₁ + y₂) = lagrangeGreen T x y₁ + lagrangeGreen T x y₂ := by
  simp only [lagrangeGreen, LinearPMap.map_add, Submodule.coe_add, inner_add_right]
  ring

theorem lagrangeGreen_sub_left (T : H →ₗ.[ℂ] H) (x₁ x₂ y : T†.domain) :
    lagrangeGreen T (x₁ - x₂) y = lagrangeGreen T x₁ y - lagrangeGreen T x₂ y := by
  simp only [lagrangeGreen, LinearPMap.map_sub, Submodule.coe_sub, inner_sub_left]
  ring

theorem lagrangeGreen_sub_right (T : H →ₗ.[ℂ] H) (x y₁ y₂ : T†.domain) :
    lagrangeGreen T x (y₁ - y₂) = lagrangeGreen T x y₁ - lagrangeGreen T x y₂ := by
  simp only [lagrangeGreen, LinearPMap.map_sub, Submodule.coe_sub, inner_sub_right]
  ring

theorem lagrangeGreen_smul_left (T : H →ₗ.[ℂ] H) (c : ℂ) (x y : T†.domain) :
    lagrangeGreen T (c • x) y = starRingEnd ℂ c * lagrangeGreen T x y := by
  simp only [lagrangeGreen, LinearPMap.map_smul, Submodule.coe_smul, inner_smul_left]
  ring

theorem lagrangeGreen_smul_right (T : H →ₗ.[ℂ] H) (c : ℂ) (x y : T†.domain) :
    lagrangeGreen T x (c • y) = c * lagrangeGreen T x y := by
  simp only [lagrangeGreen, LinearPMap.map_smul, Submodule.coe_smul, inner_smul_right]
  ring

/-- When `T` is symmetric, `lagrangeGreen` vanishes if the first argument lies in `T.domain`. -/
theorem lagrangeGreen_eq_zero_left_of_mem {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T)
    (x : T.domain) (y : T†.domain) :
    lagrangeGreen T ⟨(x : H), (hsym.le_adjoint hd).1 x.2⟩ y = 0 := by
  have hle := hsym.le_adjoint hd
  have hx : T† ⟨(x : H), hle.1 x.2⟩ = T x := (@hle.2 x ⟨(x : H), hle.1 x.2⟩ rfl).symm
  have hfa := adjoint_isFormalAdjoint hd y x
  change ⟪T† y, (x : H)⟫_ℂ = ⟪(y : H), T x⟫_ℂ at hfa
  have hfa' : ⟪T x, (y : H)⟫_ℂ = ⟪(x : H), T† y⟫_ℂ := by
    calc
      ⟪T x, (y : H)⟫_ℂ = starRingEnd ℂ ⟪(y : H), T x⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪T† y, (x : H)⟫_ℂ := by rw [hfa]
      _ = ⟪(x : H), T† y⟫_ℂ := inner_conj_symm _ _
  simp only [lagrangeGreen, hx]
  exact sub_eq_zero.mpr hfa'

/-- When `T` is symmetric, `lagrangeGreen` vanishes if the second argument lies in `T.domain`. -/
theorem lagrangeGreen_eq_zero_right_of_mem {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T)
    (x : T†.domain) (y : T.domain) :
    lagrangeGreen T x ⟨(y : H), (hsym.le_adjoint hd).1 y.2⟩ = 0 := by
  rw [lagrangeGreen_skewHermitian, lagrangeGreen_eq_zero_left_of_mem hsym hd y x,
    _root_.map_zero, neg_zero]

end LagrangeGreen

section BoundaryQuotient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `T.domain` viewed as a submodule of `T†.domain`. -/
def domInAdjoint (T : H →ₗ.[ℂ] H) : Submodule ℂ (T†.domain) :=
  T.domain.comap (T†.domain).subtype

/-- Membership in `domInAdjoint` is membership in `T.domain`. -/
theorem mem_domInAdjoint_iff (T : H →ₗ.[ℂ] H) (x : T†.domain) :
    x ∈ domInAdjoint T ↔ (x : H) ∈ T.domain :=
  Iff.rfl

/-- The von Neumann boundary quotient space `ℰ(T) = Dom(T†) / Dom(T)`. -/
def BoundarySpace (T : H →ₗ.[ℂ] H) : Type _ :=
  T†.domain ⧸ domInAdjoint T

instance (T : H →ₗ.[ℂ] H) : AddCommGroup (BoundarySpace T) :=
  inferInstanceAs (AddCommGroup (T†.domain ⧸ domInAdjoint T))

instance (T : H →ₗ.[ℂ] H) : Module ℂ (BoundarySpace T) :=
  inferInstanceAs (Module ℂ (T†.domain ⧸ domInAdjoint T))

/-- Canonical quotient map `Dom(T†) →ₗ[ℂ] BoundarySpace T`. -/
def boundaryQuot (T : H →ₗ.[ℂ] H) : T†.domain →ₗ[ℂ] BoundarySpace T :=
  (domInAdjoint T).mkQ

/-- Well-definedness of `lagrangeGreen` on cosets modulo `domInAdjoint`. -/
private theorem lagrangeGreen_quot_congr {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T)
    {x₁ x₂ y₁ y₂ : T†.domain}
    (hx : x₁ - x₂ ∈ domInAdjoint T) (hy : y₁ - y₂ ∈ domInAdjoint T) :
    lagrangeGreen T x₁ y₁ = lagrangeGreen T x₂ y₂ := by
  have hx0 : lagrangeGreen T (x₁ - x₂) y₁ = 0 := by
    have hmem : (x₁ - x₂ : T†.domain) =
        ⟨((⟨(x₁ - x₂ : T†.domain), hx⟩ : T.domain) : H),
          (hsym.le_adjoint hd).1 hx⟩ := Subtype.ext rfl
    rw [hmem]
    exact lagrangeGreen_eq_zero_left_of_mem hsym hd ⟨_, hx⟩ y₁
  have hy0 : lagrangeGreen T x₂ (y₁ - y₂) = 0 := by
    have hmem : (y₁ - y₂ : T†.domain) =
        ⟨((⟨(y₁ - y₂ : T†.domain), hy⟩ : T.domain) : H),
          (hsym.le_adjoint hd).1 hy⟩ := Subtype.ext rfl
    rw [hmem]
    exact lagrangeGreen_eq_zero_right_of_mem hsym hd x₂ ⟨_, hy⟩
  rw [lagrangeGreen_sub_left, sub_eq_zero] at hx0
  rw [lagrangeGreen_sub_right, sub_eq_zero] at hy0
  exact hx0.trans hy0

/-- The Lagrange–Green sesquilinear boundary form descended to `BoundarySpace T`. -/
def boundaryForm (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T) (hd : HasDenseDomain T) :
    BoundarySpace T → BoundarySpace T → ℂ :=
  Quotient.lift₂ (lagrangeGreen T) fun _ _ _ _ hx hy =>
    lagrangeGreen_quot_congr hsym hd
      ((Submodule.Quotient.eq (domInAdjoint T)).mp (Quotient.sound hx))
      ((Submodule.Quotient.eq (domInAdjoint T)).mp (Quotient.sound hy))

@[simp]
theorem boundaryForm_mk (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T) (hd : HasDenseDomain T)
    (x y : T†.domain) :
    boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y) = lagrangeGreen T x y :=
  rfl

theorem boundaryForm_skewHermitian (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (u v : BoundarySpace T) :
    boundaryForm T hsym hd u v = -starRingEnd ℂ (boundaryForm T hsym hd v u) := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v using Submodule.Quotient.induction_on with
    | _ y => exact lagrangeGreen_skewHermitian T x y

theorem boundaryForm_add_left (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (u₁ u₂ v : BoundarySpace T) :
    boundaryForm T hsym hd (u₁ + u₂) v =
      boundaryForm T hsym hd u₁ v + boundaryForm T hsym hd u₂ v := by
  induction u₁ using Submodule.Quotient.induction_on with
  | _ x₁ =>
    induction u₂ using Submodule.Quotient.induction_on with
    | _ x₂ =>
      induction v using Submodule.Quotient.induction_on with
      | _ y =>
        change boundaryForm T hsym hd (boundaryQuot T (x₁ + x₂)) (boundaryQuot T y) =
          boundaryForm T hsym hd (boundaryQuot T x₁) (boundaryQuot T y) +
          boundaryForm T hsym hd (boundaryQuot T x₂) (boundaryQuot T y)
        simp only [boundaryForm_mk]
        exact lagrangeGreen_add_left T x₁ x₂ y

theorem boundaryForm_add_right (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (u v₁ v₂ : BoundarySpace T) :
    boundaryForm T hsym hd u (v₁ + v₂) =
      boundaryForm T hsym hd u v₁ + boundaryForm T hsym hd u v₂ := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v₁ using Submodule.Quotient.induction_on with
    | _ y₁ =>
      induction v₂ using Submodule.Quotient.induction_on with
      | _ y₂ =>
        change boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T (y₁ + y₂)) =
          boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y₁) +
          boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y₂)
        simp only [boundaryForm_mk]
        exact lagrangeGreen_add_right T x y₁ y₂

theorem boundaryForm_smul_left (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (c : ℂ) (u v : BoundarySpace T) :
    boundaryForm T hsym hd (c • u) v =
      starRingEnd ℂ c * boundaryForm T hsym hd u v := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v using Submodule.Quotient.induction_on with
    | _ y =>
      change boundaryForm T hsym hd (boundaryQuot T (c • x)) (boundaryQuot T y) =
        starRingEnd ℂ c * boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y)
      simp only [boundaryForm_mk]
      exact lagrangeGreen_smul_left T c x y

theorem boundaryForm_smul_right (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (c : ℂ) (u v : BoundarySpace T) :
    boundaryForm T hsym hd u (c • v) = c * boundaryForm T hsym hd u v := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    induction v using Submodule.Quotient.induction_on with
    | _ y =>
      change boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T (c • y)) =
        c * boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y)
      simp only [boundaryForm_mk]
      exact lagrangeGreen_smul_right T c x y

/-- **Nondegeneracy on `BoundarySpace` for closed symmetric operators:**
via von Neumann's `T†† = T`, `lagrangeGreen T x y = 0` for all `y ∈ Dom(T†)` implies
`x ∈ Dom(T)`, hence `[x] = 0` in `BoundarySpace T`. -/
theorem boundaryForm_nondeg {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed)
    {u : BoundarySpace T}
    (hu : ∀ v : BoundarySpace T, boundaryForm T hsym hd u v = 0) :
    u = 0 := by
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    have hx_orth : ∀ y : T†.domain, ⟪T† x, (y : H)⟫_ℂ = ⟪(x : H), T† y⟫_ℂ := by
      intro y
      have h0 : boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y) = 0 :=
        hu (boundaryQuot T y)
      rw [boundaryForm_mk, lagrangeGreen, sub_eq_zero] at h0
      exact h0
    have hmem_adj2 : (x : H) ∈ T††.domain :=
      mem_adjoint_domain_of_exists (x : H) ⟨T† x, hx_orth⟩
    have hunb : IsUnbounded T := ⟨hd, isClosable_of_isSymmetric hsym hd⟩
    have hcl_eq : T†† = T := (isClosed_iff_adjoint_adjoint_eq hunb).mp hcl
    have hmem_T : (x : H) ∈ T.domain := by rwa [hcl_eq] at hmem_adj2
    exact (Submodule.Quotient.mk_eq_zero (domInAdjoint T)).mpr hmem_T

private theorem boundaryForm_re_smul_right (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (r : ℝ) (u v : BoundarySpace T) :
    (boundaryForm T hsym hd u (r • v)).re = r * (boundaryForm T hsym hd u v).re := by
  have hsmul : (r • v : BoundarySpace T) = (algebraMap ℝ ℂ r) • v :=
    (algebraMap_smul ℂ r v).symm
  rw [hsmul, boundaryForm_smul_right]
  change ((r : ℂ) * boundaryForm T hsym hd u v).re = r * (boundaryForm T hsym hd u v).re
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem boundaryForm_re_smul_left (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (r : ℝ) (u v : BoundarySpace T) :
    (boundaryForm T hsym hd (r • u) v).re = r * (boundaryForm T hsym hd u v).re := by
  have hsmul : (r • u : BoundarySpace T) = (algebraMap ℝ ℂ r) • u :=
    (algebraMap_smul ℂ r u).symm
  rw [hsmul, boundaryForm_smul_left]
  change (starRingEnd ℂ (r : ℂ) * boundaryForm T hsym hd u v).re =
    r * (boundaryForm T hsym hd u v).re
  rw [Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

private def boundaryRealFormFun (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) (u : BoundarySpace T) : Module.Dual ℝ (BoundarySpace T) where
  toFun v := (boundaryForm T hsym hd u v).re
  map_add' v₁ v₂ := by rw [boundaryForm_add_right, Complex.add_re]
  map_smul' r v := boundaryForm_re_smul_right T hsym hd r u v

/-- The real symplectic pairing `u ↦ (v ↦ Re (boundaryForm T hsym hd u v))` on
`BoundarySpace T` viewed over `ℝ`. -/
def boundaryRealForm (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T) (hd : HasDenseDomain T) :
    BoundarySpace T →ₗ[ℝ] Module.Dual ℝ (BoundarySpace T) where
  toFun := boundaryRealFormFun T hsym hd
  map_add' u₁ u₂ := LinearMap.ext fun v => by
    change (boundaryForm T hsym hd (u₁ + u₂) v).re =
      (boundaryForm T hsym hd u₁ v).re + (boundaryForm T hsym hd u₂ v).re
    rw [boundaryForm_add_left, Complex.add_re]
  map_smul' r u := LinearMap.ext fun v =>
    boundaryForm_re_smul_left T hsym hd r u v

/-- For `boundaryForm`, vanishing of its real part against all `v` is equivalent to
vanishing of the full complex pairing. -/
theorem boundaryForm_eq_zero_of_re_eq_zero (T : H →ₗ.[ℂ] H) (hsym : IsSymmetric T)
    (hd : HasDenseDomain T) {u : BoundarySpace T}
    (hre : ∀ v : BoundarySpace T, (boundaryForm T hsym hd u v).re = 0)
    (v : BoundarySpace T) :
    boundaryForm T hsym hd u v = 0 := by
  have hr : (boundaryForm T hsym hd u v).re = 0 := hre v
  have hi_raw : (boundaryForm T hsym hd u (Complex.I • v)).re = 0 := hre (Complex.I • v)
  rw [boundaryForm_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, neg_eq_zero] at hi_raw
  exact Complex.ext hr hi_raw

/-- Nondegeneracy of `boundaryRealForm` for closed densely defined symmetric operators. -/
theorem boundaryRealForm_nondeg {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed) :
    Function.Injective (boundaryRealForm T hsym hd) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  apply boundaryForm_nondeg hsym hd hcl
  apply boundaryForm_eq_zero_of_re_eq_zero
  intro v
  have hv := congrArg (fun f : Module.Dual ℝ (BoundarySpace T) => f v) hu
  simpa [boundaryRealForm, boundaryRealFormFun] using hv

end BoundaryQuotient

section ExtensionCorrespondence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Boundary submodule `S.domain / T.domain` inside `BoundarySpace T`
for an extension `T ≤ S ≤ T†`. -/
def extensionBoundarySubmodule (T S : H →ₗ.[ℂ] H) :
    Submodule ℂ (BoundarySpace T) :=
  (S.domain.comap (T†.domain).subtype).map (boundaryQuot T)

theorem mem_extensionBoundarySubmodule_iff {T S : H →ₗ.[ℂ] H}
    (hTS : T ≤ S) (x : T†.domain) :
    boundaryQuot T x ∈ extensionBoundarySubmodule T S ↔ (x : H) ∈ S.domain := by
  constructor
  · rintro ⟨y, hyS, hy_eq⟩
    have hyx : x - y ∈ domInAdjoint T := by
      have hsub := (Submodule.Quotient.eq (domInAdjoint T)).mp hy_eq
      have hneg := (domInAdjoint T).neg_mem hsub
      rwa [neg_sub] at hneg
    have hdiff_S : (x : H) - (y : H) ∈ S.domain := hTS.1 hyx
    have hx_eq : (x : H) = ((x : H) - (y : H)) + (y : H) := by abel
    rw [hx_eq]
    exact S.domain.add_mem hdiff_S hyS
  · intro hxS
    exact ⟨x, hxS, rfl⟩

/-- Two extensions `S₁, S₂` sandwiched between `T` and `T†` that induce the same
boundary submodule are equal as unbounded operators (`LinearPMap`). -/
theorem eq_of_extensionBoundarySubmodule_eq {T S₁ S₂ : H →ₗ.[ℂ] H}
    (hTS₁ : T ≤ S₁) (hS₁T : S₁ ≤ T†)
    (hTS₂ : T ≤ S₂) (hS₂T : S₂ ≤ T†)
    (hdom : extensionBoundarySubmodule T S₁ = extensionBoundarySubmodule T S₂) :
    S₁ = S₂ := by
  have hdom_eq : S₁.domain = S₂.domain := by
    ext x
    constructor
    · intro hx₁
      have hxT : x ∈ T†.domain := hS₁T.1 hx₁
      have hmem₁ : boundaryQuot T ⟨x, hxT⟩ ∈ extensionBoundarySubmodule T S₁ :=
        (mem_extensionBoundarySubmodule_iff hTS₁ ⟨x, hxT⟩).mpr hx₁
      rw [hdom] at hmem₁
      exact (mem_extensionBoundarySubmodule_iff hTS₂ ⟨x, hxT⟩).mp hmem₁
    · intro hx₂
      have hxT : x ∈ T†.domain := hS₂T.1 hx₂
      have hmem₂ : boundaryQuot T ⟨x, hxT⟩ ∈ extensionBoundarySubmodule T S₂ :=
        (mem_extensionBoundarySubmodule_iff hTS₂ ⟨x, hxT⟩).mpr hx₂
      rw [← hdom] at hmem₂
      exact (mem_extensionBoundarySubmodule_iff hTS₁ ⟨x, hxT⟩).mp hmem₂
  refine LinearPMap.eq_of_eq_graph ?_
  ext ⟨x, y⟩
  rw [LinearPMap.mem_graph_iff, LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x₁, hx₁, hy₁⟩
    have hx₂ : (x₁ : H) ∈ S₂.domain := hdom_eq ▸ x₁.2
    refine ⟨⟨(x₁ : H), hx₂⟩, hx₁, ?_⟩
    have h₁ : S₁ x₁ = T† ⟨(x₁ : H), hS₁T.1 x₁.2⟩ := @hS₁T.2 x₁ ⟨(x₁ : H), hS₁T.1 x₁.2⟩ rfl
    have h₂ : S₂ ⟨(x₁ : H), hx₂⟩ = T† ⟨(x₁ : H), hS₂T.1 hx₂⟩ :=
      @hS₂T.2 ⟨(x₁ : H), hx₂⟩ ⟨(x₁ : H), hS₂T.1 hx₂⟩ rfl
    exact h₂.trans (h₁.symm.trans hy₁)
  · rintro ⟨x₂, hx₂, hy₂⟩
    have hx₁ : (x₂ : H) ∈ S₁.domain := hdom_eq.symm ▸ x₂.2
    refine ⟨⟨(x₂ : H), hx₁⟩, hx₂, ?_⟩
    have h₁ : S₁ ⟨(x₂ : H), hx₁⟩ = T† ⟨(x₂ : H), hS₁T.1 hx₁⟩ :=
      @hS₁T.2 ⟨(x₂ : H), hx₁⟩ ⟨(x₂ : H), hS₁T.1 hx₁⟩ rfl
    have h₂ : S₂ x₂ = T† ⟨(x₂ : H), hS₂T.1 x₂.2⟩ := @hS₂T.2 x₂ ⟨(x₂ : H), hS₂T.1 x₂.2⟩ rfl
    exact h₁.trans (h₂.symm.trans hy₂)

/-- An extension `T ≤ S ≤ T†` is symmetric iff its boundary submodule is isotropic
with respect to `boundaryRealForm`. -/
theorem isSymmetric_iff_isIsotropic_boundary {T S : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hTS : T ≤ S) (hST : S ≤ T†) :
    IsSymmetric S ↔
      IsIsotropic (boundaryRealForm T hsym hd)
        ((extensionBoundarySubmodule T S).restrictScalars ℝ) := by
  constructor
  · intro hS_sym u hu
    rw [mem_orthogonal_iff]
    intro v hv
    induction u using Submodule.Quotient.induction_on with
    | _ x =>
      induction v using Submodule.Quotient.induction_on with
      | _ y =>
        have hxS : (x : H) ∈ S.domain :=
          (mem_extensionBoundarySubmodule_iff hTS x).mp hu
        have hyS : (y : H) ∈ S.domain :=
          (mem_extensionBoundarySubmodule_iff hTS y).mp hv
        have hx_eq : T† x = S ⟨(x : H), hxS⟩ := (@hST.2 ⟨(x : H), hxS⟩ x rfl).symm
        have hy_eq : T† y = S ⟨(y : H), hyS⟩ := (@hST.2 ⟨(y : H), hyS⟩ y rfl).symm
        have hsym_xy := hS_sym ⟨(x : H), hxS⟩ ⟨(y : H), hyS⟩
        change (boundaryForm T hsym hd (boundaryQuot T x) (boundaryQuot T y)).re = 0
        rw [boundaryForm_mk, lagrangeGreen, hx_eq, hy_eq, hsym_xy, sub_self, Complex.zero_re]
  · intro hiso x y
    have hxT : (x : H) ∈ T†.domain := hST.1 x.2
    have hyT : (y : H) ∈ T†.domain := hST.1 y.2
    have hre : ∀ c : ℂ,
        (lagrangeGreen T ⟨(x : H), hxT⟩ ⟨c • (y : H), hST.1 (S.domain.smul_mem c y.2)⟩).re = 0 := by
      intro c
      have hu : boundaryQuot T ⟨(x : H), hxT⟩ ∈
          (extensionBoundarySubmodule T S).restrictScalars ℝ :=
        (mem_extensionBoundarySubmodule_iff hTS ⟨(x : H), hxT⟩).mpr x.2
      have hv : boundaryQuot T ⟨c • (y : H), hST.1 (S.domain.smul_mem c y.2)⟩ ∈
          (extensionBoundarySubmodule T S).restrictScalars ℝ :=
        (mem_extensionBoundarySubmodule_iff hTS _).mpr (S.domain.smul_mem c y.2)
      have horth := (mem_orthogonal_iff _ _ _).mp (hiso hu) _ hv
      rw [← boundaryForm_mk T hsym hd]
      simpa [boundaryRealForm, boundaryRealFormFun] using horth
    have hr : (lagrangeGreen T ⟨(x : H), hxT⟩ ⟨(y : H), hyT⟩).re = 0 := by
      simpa using hre 1
    have hi : (lagrangeGreen T ⟨(x : H), hxT⟩ ⟨(y : H), hyT⟩).im = 0 := by
      have hI := hre Complex.I
      have hsmul : (⟨Complex.I • (y : H), hST.1 (S.domain.smul_mem Complex.I y.2)⟩ : T†.domain) =
          Complex.I • (⟨(y : H), hyT⟩ : T†.domain) := rfl
      rw [hsmul, lagrangeGreen_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_eq_zero] at hI
      exact hI
    have h0 : lagrangeGreen T ⟨(x : H), hxT⟩ ⟨(y : H), hyT⟩ = 0 := Complex.ext hr hi
    have hx_eq : S x = T† ⟨(x : H), hxT⟩ := @hST.2 x ⟨(x : H), hxT⟩ rfl
    have hy_eq : S y = T† ⟨(y : H), hyT⟩ := @hST.2 y ⟨(y : H), hyT⟩ rfl
    rw [hx_eq, hy_eq]
    exact sub_eq_zero.mp h0

/-- **Self-adjoint extension implies Lagrangian boundary subspace:**
every self-adjoint extension `S` of a densely defined symmetric operator `T`
yields a `boundaryRealForm`-Lagrangian submodule in `BoundarySpace T`. -/
theorem isLagrangian_extensionBoundarySubmodule {T S : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hTS : T ≤ S) (hsa : IsSelfAdjoint S) :
    IsLagrangian (boundaryRealForm T hsym hd)
      ((extensionBoundarySubmodule T S).restrictScalars ℝ) := by
  have hST : S ≤ T† := le_adjoint_of_le_of_isSelfAdjoint hd hTS hsa
  have hS_sym : IsSymmetric S :=
    (isSymmetric_iff_le_adjoint (hd.mono hTS.1)).mpr (by rw [show S† = S from hsa])
  have hiso : IsIsotropic (boundaryRealForm T hsym hd)
      ((extensionBoundarySubmodule T S).restrictScalars ℝ) :=
    (isSymmetric_iff_isIsotropic_boundary hsym hd hTS hST).mp hS_sym
  apply le_antisymm hiso
  intro u hu
  rw [mem_orthogonal_iff] at hu
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    have hre : ∀ s : S.domain,
        (lagrangeGreen T x ⟨(s : H), hST.1 s.2⟩).re = 0 := by
      intro s
      have hs : boundaryQuot T ⟨(s : H), hST.1 s.2⟩ ∈
          (extensionBoundarySubmodule T S).restrictScalars ℝ :=
        (mem_extensionBoundarySubmodule_iff hTS ⟨(s : H), hST.1 s.2⟩).mpr s.2
      have hhu := hu (boundaryQuot T ⟨(s : H), hST.1 s.2⟩) hs
      change (boundaryForm T hsym hd (boundaryQuot T x)
        (boundaryQuot T ⟨(s : H), hST.1 s.2⟩)).re = 0 at hhu
      simpa using hhu
    have horth_S : ∀ s : S.domain, ⟪T† x, (s : H)⟫_ℂ = ⟪(x : H), S s⟫_ℂ := by
      intro s
      have hr : (lagrangeGreen T x ⟨(s : H), hST.1 s.2⟩).re = 0 := hre s
      have hi : (lagrangeGreen T x ⟨(s : H), hST.1 s.2⟩).im = 0 := by
        have hI := hre (Complex.I • s)
        have hsmul : (⟨((Complex.I • s : S.domain) : H), hST.1 (Complex.I • s).2⟩ : T†.domain) =
            Complex.I • (⟨(s : H), hST.1 s.2⟩ : T†.domain) := rfl
        rw [hsmul, lagrangeGreen_smul_right, Complex.mul_re, Complex.I_re, Complex.I_im,
          zero_mul, one_mul, zero_sub, neg_eq_zero] at hI
        exact hI
      have h0 : lagrangeGreen T x ⟨(s : H), hST.1 s.2⟩ = 0 :=
        Complex.ext (by simpa using hr) (by simpa using hi)
      have hs_eq : T† ⟨(s : H), hST.1 s.2⟩ = S s := (@hST.2 s ⟨(s : H), hST.1 s.2⟩ rfl).symm
      rw [lagrangeGreen, hs_eq, sub_eq_zero] at h0
      exact h0
    have hx_adjS : (x : H) ∈ S†.domain := mem_adjoint_domain_of_exists (x : H) ⟨T† x, horth_S⟩
    have hxS : (x : H) ∈ S.domain := by rwa [show S† = S from hsa] at hx_adjS
    exact (mem_extensionBoundarySubmodule_iff hTS x).mpr hxS

/-- Canonical operator extension associated to a boundary submodule `L ≤ BoundarySpace T`:
the restriction of `T†` to the preimage `L.comap (boundaryQuot T)`. -/
def boundaryExtension (T : H →ₗ.[ℂ] H) (L : Submodule ℂ (BoundarySpace T)) : H →ₗ.[ℂ] H :=
  T†.domRestrict ((L.comap (boundaryQuot T)).map (T†.domain).subtype)

theorem boundaryExtension_le_adjoint (T : H →ₗ.[ℂ] H) (L : Submodule ℂ (BoundarySpace T)) :
    boundaryExtension T L ≤ T† :=
  T†.domRestrict_le

theorem mem_boundaryExtension_domain_iff (T : H →ₗ.[ℂ] H)
    (L : Submodule ℂ (BoundarySpace T)) (x : H) :
    x ∈ (boundaryExtension T L).domain ↔
      ∃ hx : x ∈ T†.domain, boundaryQuot T ⟨x, hx⟩ ∈ L := by
  change x ∈ (T†.domRestrict ((L.comap (boundaryQuot T)).map (T†.domain).subtype)).domain ↔ _
  rw [LinearPMap.domRestrict_domain, Submodule.mem_inf]
  constructor
  · rintro ⟨⟨y, hyL, hyx⟩, hx⟩
    refine ⟨hx, ?_⟩
    have hy_eq : y = ⟨x, hx⟩ := Subtype.ext hyx
    rwa [← hy_eq]
  · rintro ⟨hx, hq⟩
    exact ⟨⟨⟨x, hx⟩, hq, rfl⟩, hx⟩

theorem le_boundaryExtension {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (L : Submodule ℂ (BoundarySpace T)) :
    T ≤ boundaryExtension T L := by
  have hle := hsym.le_adjoint hd
  refine ⟨?_, fun {x} {y} hxy => ?_⟩
  · intro x hx
    rw [mem_boundaryExtension_domain_iff]
    refine ⟨hle.1 hx, ?_⟩
    have h0 : boundaryQuot T ⟨x, hle.1 hx⟩ = 0 :=
      (Submodule.Quotient.mk_eq_zero (domInAdjoint T)).mpr hx
    rw [h0]
    exact L.zero_mem
  · have hy_adj : (y : H) ∈ T†.domain := (boundaryExtension_le_adjoint T L).1 y.2
    have h₁ := @hle.2 x ⟨(y : H), hy_adj⟩ hxy
    have hle_b := boundaryExtension_le_adjoint T L
    have h₂ := @hle_b.2 y ⟨(y : H), hy_adj⟩ rfl
    exact h₁.trans h₂.symm

theorem extensionBoundarySubmodule_boundaryExtension {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (L : Submodule ℂ (BoundarySpace T)) :
    extensionBoundarySubmodule T (boundaryExtension T L) = L := by
  ext u
  induction u using Submodule.Quotient.induction_on with
  | _ x =>
    change boundaryQuot T x ∈ extensionBoundarySubmodule T (boundaryExtension T L) ↔
      boundaryQuot T x ∈ L
    rw [mem_extensionBoundarySubmodule_iff (le_boundaryExtension hsym hd L) x,
      mem_boundaryExtension_domain_iff]
    exact ⟨fun ⟨_, hq⟩ => hq, fun hq => ⟨x.2, hq⟩⟩

end ExtensionCorrespondence

section FiniteBoundaryRigidity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unbounded-Operator Finite-Boundary Lagrangian Rigidity Theorem:**
for any closed densely defined symmetric operator `T : H →ₗ.[ℂ] H` with finite-dimensional
boundary space `BoundarySpace T`, if `L₀` is a half-dimensional `boundaryRealForm`-isotropic
`ℂ`-submodule, then every self-adjoint extension `S` of `T` whose boundary subspace contains `L₀`
is **uniquely equal** to `boundaryExtension T L₀`. -/
theorem unique_selfAdjoint_extension_of_isotropic_half_dim
    {T S : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed)
    [FiniteDimensional ℂ (BoundarySpace T)]
    (L₀ : Submodule ℂ (BoundarySpace T))
    (hL₀_iso : IsIsotropic (boundaryRealForm T hsym hd) (L₀.restrictScalars ℝ))
    (hL₀_dim : 2 * Module.finrank ℂ L₀ = Module.finrank ℂ (BoundarySpace T))
    (hTS : T ≤ S) (hsa : IsSelfAdjoint S)
    (hcontain : L₀ ≤ extensionBoundarySubmodule T S) :
    S = boundaryExtension T L₀ := by
  have : FiniteDimensional ℝ (BoundarySpace T) :=
    FiniteDimensional.trans ℝ ℂ (BoundarySpace T)
  have hS_lag := isLagrangian_extensionBoundarySubmodule hsym hd hTS hsa
  have hreal_dim :
      2 * Module.finrank ℝ (L₀.restrictScalars ℝ) =
        Module.finrank ℝ (BoundarySpace T) := by
    have h1 := Module.finrank_mul_finrank ℝ ℂ L₀
    have h2 := Module.finrank_mul_finrank ℝ ℂ (BoundarySpace T)
    rw [Complex.finrank_real_complex] at h1 h2
    change 2 * Module.finrank ℝ L₀ = Module.finrank ℝ (BoundarySpace T)
    linarith [h1, h2, hL₀_dim]
  have hcontain_real :
      L₀.restrictScalars ℝ ≤ (extensionBoundarySubmodule T S).restrictScalars ℝ :=
    hcontain
  have hL_eq_real :
      (extensionBoundarySubmodule T S).restrictScalars ℝ = L₀.restrictScalars ℝ :=
    unique_lagrangian_containing (boundaryRealForm T hsym hd)
      (boundaryRealForm_nondeg hsym hd hcl) hL₀_iso hreal_dim hS_lag hcontain_real
  have hL_eq :
      extensionBoundarySubmodule T S =
      extensionBoundarySubmodule T (boundaryExtension T L₀) := by
    rw [extensionBoundarySubmodule_boundaryExtension hsym hd L₀]
    ext u
    exact iff_of_eq (congrArg (fun M : Submodule ℝ (BoundarySpace T) => u ∈ M) hL_eq_real)
  exact eq_of_extensionBoundarySubmodule_eq hTS
    (le_adjoint_of_le_of_isSelfAdjoint hd hTS hsa)
    (le_boundaryExtension hsym hd L₀)
    (boundaryExtension_le_adjoint T L₀) hL_eq

/-- **Bridge to `ProlateBoundaryDarbouxModel`:**
if a closed densely defined symmetric operator `T : H →ₗ.[ℂ] H` admits a `ℂ`-linear isomorphism
`e : BoundarySpace T ≃ₗ[ℂ] (Fin 8 → ℂ)` intertwining `boundaryForm` with
`prolateSesquiOmega`, then any self-adjoint extension `S` of `T` whose boundary space
contains the 4 preimages `e.symm e₀, e.symm e₂, e.symm e₄, e.symm e₆` is **uniquely equal**
to `boundaryExtension T (L0_prolate.comap e.toLinearMap)`. -/
theorem unique_selfAdjoint_extension_of_prolate_iso
    {T S : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed)
    (e : BoundarySpace T ≃ₗ[ℂ] (Fin 8 → ℂ))
    (he_symp : ∀ u v : BoundarySpace T,
      boundaryForm T hsym hd u v = prolateSesquiOmega (e u) (e v))
    (hTS : T ≤ S) (hsa : IsSelfAdjoint S)
    (h0 : e.symm (Pi.single (0 : Fin 8) (1 : ℂ)) ∈ extensionBoundarySubmodule T S)
    (h2 : e.symm (Pi.single (2 : Fin 8) (1 : ℂ)) ∈ extensionBoundarySubmodule T S)
    (h4 : e.symm (Pi.single (4 : Fin 8) (1 : ℂ)) ∈ extensionBoundarySubmodule T S)
    (h6 : e.symm (Pi.single (6 : Fin 8) (1 : ℂ)) ∈ extensionBoundarySubmodule T S) :
    S = boundaryExtension T (L0_prolate.comap e.toLinearMap) := by
  have : FiniteDimensional ℂ (BoundarySpace T) := e.symm.finiteDimensional
  let L₀ : Submodule ℂ (BoundarySpace T) := L0_prolate.comap e.toLinearMap
  have hL₀_iso : IsIsotropic (boundaryRealForm T hsym hd) (L₀.restrictScalars ℝ) := by
    intro u hu
    rw [mem_orthogonal_iff]
    intro v hv
    have hu' : e u ∈ L0_prolate.restrictScalars ℝ := hu
    have hv' : e v ∈ L0_prolate.restrictScalars ℝ := hv
    have horth := (mem_orthogonal_iff _ _ _).mp (L0_real_isotropic hu') _ hv'
    change (boundaryForm T hsym hd u v).re = 0
    rw [he_symp u v]
    exact horth
  have hL₀_dim : 2 * Module.finrank ℂ L₀ = Module.finrank ℂ (BoundarySpace T) := by
    have hmap : L₀.map e.toLinearMap = L0_prolate := by
      ext y
      simp only [L₀, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
      constructor
      · rintro ⟨x, hx, hyx⟩
        simpa [← hyx] using hx
      · intro hy
        exact ⟨e.symm y, by simpa using hy, e.apply_symm_apply y⟩
    have hfin_L₀ : Module.finrank ℂ L₀ = 4 := by
      have heq := (Submodule.equivMapOfInjective e.toLinearMap e.injective L₀).finrank_eq
      rw [hmap, L0_finrank] at heq
      exact heq
    have hfin_amb : Module.finrank ℂ (BoundarySpace T) = 8 := by
      rw [e.finrank_eq, Module.finrank_fin_fun]
    rw [hfin_L₀, hfin_amb]
  have hcontain : L₀ ≤ extensionBoundarySubmodule T S := by
    have hL₀_span : L₀ = Submodule.span ℂ
        {e.symm (Pi.single (0 : Fin 8) (1 : ℂ)), e.symm (Pi.single 2 1),
          e.symm (Pi.single 4 1), e.symm (Pi.single 6 1)} := by
      have hpre := congrArg (Submodule.map e.symm.toLinearMap) L0_eq_span_even_basis
      have hmap_L₀ : L0_prolate.map e.symm.toLinearMap = L₀ := by
        ext x
        simp only [L₀, Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩; simpa using hy
        · intro hx; exact ⟨e x, hx, e.symm_apply_apply x⟩
      rw [hmap_L₀, Submodule.map_span] at hpre
      simpa [Set.image_insert_eq, Set.image_singleton] using hpre
    rw [hL₀_span, Submodule.span_le]
    rintro v (rfl | rfl | rfl | rfl)
    · exact h0
    · exact h2
    · exact h4
    · exact h6
  exact unique_selfAdjoint_extension_of_isotropic_half_dim hsym hd hcl L₀ hL₀_iso hL₀_dim
    hTS hsa hcontain

end FiniteBoundaryRigidity

section DeficiencyDecomposition

open scoped InnerProductSpace
open InfoGeometry.OperatorAlgebra.UnboundedCayleyTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The `+i` deficiency subspace `ker(T† - i I)` inside `T†.domain`. -/
def deficiencyPlus (T : H →ₗ.[ℂ] H) : Submodule ℂ (T†.domain) where
  carrier := { x : T†.domain | T† x = Complex.I • (x : H) }
  zero_mem' := by simp
  add_mem' hx hy := by
    change T† (_ + _) = Complex.I • ((_ + _ : T†.domain) : H)
    rw [LinearPMap.map_add, Submodule.coe_add, hx, hy, smul_add]
  smul_mem' c x hx := by
    change T† (c • x) = Complex.I • ((c • x : T†.domain) : H)
    rw [LinearPMap.map_smul, Submodule.coe_smul, hx, smul_comm]

/-- The `-i` deficiency subspace `ker(T† + i I)` inside `T†.domain`. -/
def deficiencyMinus (T : H →ₗ.[ℂ] H) : Submodule ℂ (T†.domain) where
  carrier := { x : T†.domain | T† x = (-Complex.I) • (x : H) }
  zero_mem' := by simp
  add_mem' hx hy := by
    change T† (_ + _) = (-Complex.I) • ((_ + _ : T†.domain) : H)
    rw [LinearPMap.map_add, Submodule.coe_add, hx, hy, smul_add]
  smul_mem' c x hx := by
    change T† (c • x) = (-Complex.I) • ((c • x : T†.domain) : H)
    rw [LinearPMap.map_smul, Submodule.coe_smul, hx, smul_comm]

@[simp]
theorem mem_deficiencyPlus_iff (T : H →ₗ.[ℂ] H) (x : T†.domain) :
    x ∈ deficiencyPlus T ↔ T† x = Complex.I • (x : H) :=
  Iff.rfl

@[simp]
theorem mem_deficiencyMinus_iff (T : H →ₗ.[ℂ] H) (x : T†.domain) :
    x ∈ deficiencyMinus T ↔ T† x = (-Complex.I) • (x : H) :=
  Iff.rfl

/-- Canonical linear map sending `(n₊, n₋) ∈ deficiencyPlus T × deficiencyMinus T`
to the coset `[n₊ + n₋] ∈ BoundarySpace T`. -/
noncomputable def deficiencyProdToBoundary (T : H →ₗ.[ℂ] H) :
    (deficiencyPlus T × deficiencyMinus T) →ₗ[ℂ] BoundarySpace T where
  toFun p := boundaryQuot T (p.1.1 + p.2.1)
  map_add' p q := by
    change boundaryQuot T ((p.1.1 + q.1.1) + (p.2.1 + q.2.1)) =
      boundaryQuot T (p.1.1 + p.2.1) + boundaryQuot T (q.1.1 + q.2.1)
    rw [← LinearMap.map_add, add_add_add_comm]
  map_smul' c p := by
    change boundaryQuot T (c • p.1.1 + c • p.2.1) = c • boundaryQuot T (p.1.1 + p.2.1)
    rw [← smul_add, LinearMap.map_smul]

/-- Uniqueness half of von Neumann's first formula: `T.domain ∩ (N₊ + N₋) = {0}` and `N₊ ∩ N₋ = {0}`. -/
private theorem deficiencyProdToBoundary_injective {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) :
    Function.Injective (deficiencyProdToBoundary T) := by
  rw [injective_iff_map_eq_zero]
  intro ⟨nPlus, nMinus⟩ hzero
  have hmem : nPlus.1 + nMinus.1 ∈ domInAdjoint T := by
    change (domInAdjoint T).mkQ (nPlus.1 + nMinus.1) = 0 at hzero
    exact (Submodule.Quotient.mk_eq_zero _).mp hzero
  let u : T.domain := ⟨(nPlus.1 + nMinus.1 : T†.domain), hmem⟩
  have hu_le := hsym.le_adjoint hd
  let uDom : T†.domain := ⟨(u : H), hu_le.1 u.2⟩
  have huDom_eq : uDom = nPlus.1 + nMinus.1 := Subtype.ext rfl
  have hu_adj : T† uDom = T u := (@hu_le.2 u uDom rfl).symm
  have hnPlus : T† nPlus.1 = Complex.I • (nPlus.1 : H) := nPlus.2
  have hnMinus : T† nMinus.1 = (-Complex.I) • (nMinus.1 : H) := nMinus.2
  have hsum_adj : T† uDom = T† nPlus.1 + T† nMinus.1 := by
    rw [huDom_eq, LinearPMap.map_add]
  have hplus_eq : plusI T u = (2 * Complex.I) • (nPlus.1 : H) := by
    have hu_val : (u : H) = (nPlus.1 : H) + (nMinus.1 : H) := congrArg Subtype.val huDom_eq
    rw [plusI_apply, ← hu_adj, hsum_adj, hnPlus, hnMinus, hu_val, smul_add]
    have htwo : Complex.I • (nPlus.1 : H) + Complex.I • (nPlus.1 : H) = (2 * Complex.I) • (nPlus.1 : H) := by
      rw [two_mul, add_smul]
    calc
      Complex.I • (nPlus.1 : H) + (-Complex.I) • (nMinus.1 : H) +
          (Complex.I • (nPlus.1 : H) + Complex.I • (nMinus.1 : H))
        = (Complex.I • (nPlus.1 : H) + Complex.I • (nPlus.1 : H)) +
            ((-Complex.I) • (nMinus.1 : H) + Complex.I • (nMinus.1 : H)) := by abel
      _ = (2 * Complex.I) • (nPlus.1 : H) + 0 := by
          rw [htwo, neg_smul, neg_add_cancel]
      _ = (2 * Complex.I) • (nPlus.1 : H) := add_zero _
  have horth : ∀ v : T.domain, ⟪(nPlus.1 : H), plusI T v⟫_ℂ = 0 :=
    (orthogonal_range_plusI_iff hd (nPlus.1 : H)).2 ⟨nPlus.1.2, hnPlus⟩
  have hinner0 : ⟪(nPlus.1 : H), (2 * Complex.I) • (nPlus.1 : H)⟫_ℂ = 0 := by
    rw [← hplus_eq]
    exact horth u
  have hnPlus_zero_H : (nPlus.1 : H) = 0 := by
    rw [inner_smul_right, inner_self_eq_norm_sq_to_K] at hinner0
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have hsq0 : ((‖(nPlus.1 : H)‖ : ℂ) ^ 2) = 0 := (mul_eq_zero.mp hinner0).resolve_left h2i
    have hnorm0 : ‖(nPlus.1 : H)‖ = 0 := by
      have : (‖(nPlus.1 : H)‖ : ℂ) = 0 := sq_eq_zero_iff.mp hsq0
      exact_mod_cast this
    exact norm_eq_zero.mp hnorm0
  have hnPlus_zero : nPlus = 0 := Subtype.ext (Subtype.ext hnPlus_zero_H)
  have hplusI_zero : plusI T u = (plusI T) 0 := by
    rw [hplus_eq, hnPlus_zero_H, smul_zero, LinearMap.map_zero]
  have hu_zero : u = 0 := plusI_injective hsym hplusI_zero
  have huDom_zero : uDom = 0 := Subtype.ext (congrArg (Subtype.val : T.domain → H) hu_zero)
  have hnMinus_zero : nMinus = 0 := by
    apply Subtype.ext
    have hadd : nPlus.1 + nMinus.1 = 0 := by rw [← huDom_eq, huDom_zero]
    have hp0 : nPlus.1 = 0 := congrArg Subtype.val hnPlus_zero
    simpa [hp0] using hadd
  exact Prod.ext hnPlus_zero hnMinus_zero

/-- Existence half of von Neumann's first formula: every `x ∈ Dom(T†)` decomposes as
`u + n₊ + n₋` with `u ∈ Dom(T)`, `n₊ ∈ ker(T† - i)`, `n₋ ∈ ker(T† + i)`. -/
private theorem deficiencyProdToBoundary_surjective {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed) :
    Function.Surjective (deficiencyProdToBoundary T) := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (domInAdjoint T) q
  let K : Submodule ℂ H := LinearMap.range (plusI T)
  have hK_closed : IsClosed (K : Set H) := isClosed_range_plusI hsym hcl
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let v : H := T† x + Complex.I • (x : H)
  let w : H := K.starProjection v
  have hw_mem : w ∈ K := Submodule.starProjection_apply_mem K v
  obtain ⟨u, hu_eq⟩ := hw_mem
  have hu_eq' : plusI T u = w := hu_eq
  have hvw_orth : ∀ z : T.domain, ⟪v - w, plusI T z⟫_ℂ = 0 := by
    intro z
    have hmem_orth : v - w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal v
    exact (Submodule.mem_orthogonal' K (v - w)).1 hmem_orth (plusI T z) ⟨z, rfl⟩
  obtain ⟨hvw_dom, hvw_adj⟩ := (orthogonal_range_plusI_iff hd (v - w)).1 hvw_orth
  let vwDom : T†.domain := ⟨v - w, hvw_dom⟩
  have hvw_mem : vwDom ∈ deficiencyPlus T := hvw_adj
  let c : ℂ := (2 * Complex.I)⁻¹
  let nPlus : deficiencyPlus T := ⟨c • vwDom, (deficiencyPlus T).smul_mem c hvw_mem⟩
  have hc2i : c * (2 * Complex.I) = 1 := inv_mul_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hnPlus_eq : (2 * Complex.I) • (nPlus.1 : H) = v - w := by
    change (2 * Complex.I) • (c • (v - w)) = v - w
    rw [smul_smul, mul_comm (2 * Complex.I) c, hc2i, one_smul]
  have hu_le := hsym.le_adjoint hd
  let uDom : T†.domain := ⟨(u : H), hu_le.1 u.2⟩
  have hu_adj : T† uDom = T u := (@hu_le.2 u uDom rfl).symm
  let nMinusDom : T†.domain := x - uDom - nPlus.1
  have hnMinus_mem : nMinusDom ∈ deficiencyMinus T := by
    rw [mem_deficiencyMinus_iff]
    have hnPlus_adj : T† nPlus.1 = Complex.I • (nPlus.1 : H) := nPlus.2
    have h2i_nPlus : T† nPlus.1 + Complex.I • (nPlus.1 : H) = v - w := by
      rw [hnPlus_adj, ← two_smul ℂ, smul_smul]
      exact hnPlus_eq
    have hu_plusI : T† uDom + Complex.I • (uDom : H) = w := by
      rw [hu_adj]
      simpa [plusI_apply] using hu_eq'
    have hsum0 : T† nMinusDom + Complex.I • (nMinusDom : H) = 0 := by
      change T† (x - uDom - nPlus.1) + Complex.I • ((x - uDom - nPlus.1 : T†.domain) : H) = 0
      rw [LinearPMap.map_sub, LinearPMap.map_sub, Submodule.coe_sub, Submodule.coe_sub,
        smul_sub, smul_sub]
      calc
        T† x - T† uDom - T† nPlus.1 +
            (Complex.I • (x : H) - Complex.I • (uDom : H) - Complex.I • (nPlus.1 : H))
          = (T† x + Complex.I • (x : H)) - (T† uDom + Complex.I • (uDom : H)) -
              (T† nPlus.1 + Complex.I • (nPlus.1 : H)) := by abel
        _ = v - w - (v - w) := by rw [hu_plusI, h2i_nPlus]
        _ = 0 := sub_self _
    rw [add_eq_zero_iff_eq_neg] at hsum0
    rw [hsum0, neg_smul]
  let nMinus : deficiencyMinus T := ⟨nMinusDom, hnMinus_mem⟩
  refine ⟨(nPlus, nMinus), ?_⟩
  change (Submodule.Quotient.mk (nPlus.1 + nMinus.1) : BoundarySpace T) =
    Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq]
  have hdiff : nPlus.1 + nMinus.1 - x = -uDom := by
    change nPlus.1 + (x - uDom - nPlus.1) - x = -uDom
    abel
  rw [hdiff, Submodule.neg_mem_iff]
  exact u.2

/-- **Von Neumann's First Formula:** for any densely defined closed symmetric operator `T`,
`BoundarySpace T = Dom(T†)/Dom(T)` is linearly isomorphic to
`deficiencyPlus T × deficiencyMinus T = ker(T† - i) × ker(T† + i)`. -/
noncomputable def BoundarySpace_equiv_deficiencyProd {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed) :
    BoundarySpace T ≃ₗ[ℂ] deficiencyPlus T × deficiencyMinus T :=
  (LinearEquiv.ofBijective (deficiencyProdToBoundary T)
    ⟨deficiencyProdToBoundary_injective hsym hd,
      deficiencyProdToBoundary_surjective hsym hd hcl⟩).symm

/-- Dimension formula `dim(BoundarySpace T) = n₊(T) + n₋(T)` for closed densely defined
symmetric operators. -/
theorem finrank_boundarySpace_eq_add {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed)
    [FiniteDimensional ℂ (deficiencyPlus T)] [FiniteDimensional ℂ (deficiencyMinus T)] :
    Module.finrank ℂ (BoundarySpace T) =
      Module.finrank ℂ (deficiencyPlus T) + Module.finrank ℂ (deficiencyMinus T) := by
  have heq := (BoundarySpace_equiv_deficiencyProd hsym hd hcl).finrank_eq
  rw [heq, Module.finrank_prod]

/-- If both deficiency subspaces are finite-dimensional, then `BoundarySpace T` is
finite-dimensional. -/
theorem finiteDimensional_boundarySpace_of_deficiency {T : H →ₗ.[ℂ] H}
    (hsym : IsSymmetric T) (hd : HasDenseDomain T) (hcl : T.IsClosed)
    [FiniteDimensional ℂ (deficiencyPlus T)] [FiniteDimensional ℂ (deficiencyMinus T)] :
    FiniteDimensional ℂ (BoundarySpace T) :=
  (BoundarySpace_equiv_deficiencyProd hsym hd hcl).symm.finiteDimensional

end DeficiencyDecomposition

end InfoGeometry.OperatorAlgebra.UnboundedLagrangeGreenBoundary
