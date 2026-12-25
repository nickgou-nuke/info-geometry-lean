/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Homotopy.Lifting

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Punctured Celestial Spheres, de Rham Cohomology, and Logarithmic Monodromy

This module formalizes the complex-analytic and cohomological foundation for
Majorana constellations on punctured celestial spheres `ℂ \ S` and `ℂℙ¹ \ S`:

1. **Majorana Star Polynomials & Punctured Celestial Domains**:
   - `majoranaStarPoly a stars z = a * ∏ m : Fin r, (z - stars m)` for
     `a : ℂ` and `stars : Fin r → ℂ`.
   - `puncturedPlane S`, `puncturedRiemannSphere S`, and
     `puncturedRiemannSphereFinite S`.
2. **Logarithmic Derivative & Projective `ℂ×`-Invariance**:
   - `logDeriv_majoranaStarPoly` and `logDeriv_const_mul_invariant`.
3. **Native Mathlib de Rham 1-Cohomology `DeRhamH1 U hU`**:
   - `holomorphicOneForm f` via `f z • ContinuousLinearMap.id ℝ ℂ` and
     Cauchy–Riemann closedness `holomorphicOneForm_closed` (`extDeriv = 0`).
   - `ClosedOneForm U hU`, `ExactOneForm U hU`, and `DeRhamH1 U hU` for any
     open `U ⊆ ℂ`, with `ℂ`-scalar closure via `fderivWithin_const_smul` +
     `alternatizeUncurryFin_smul` and `d² = 0` via
     `extDerivWithin_extDerivWithin_apply`.
4. **Local Exactness vs. Global Period Obstruction & Residues**:
   - Local holomorphic primitives on open balls (`DifferentiableOn.isExactOn_ball`)
     and continuous logarithm branches on open simply connected subdomains
     (`Complex.exists_continuousOn_eqOn_exp_comp`).
   - `circleIntegral_logDeriv_majoranaStarPoly` (`2 * π * I * #enclosed`),
     `exactOneForm_circle_integral_zero` via real chain-rule `intervalIntegral`,
     `logDeriv_not_isExactOn_of_isolated_star` via
     `circleIntegral.integral_eq_zero_of_hasDerivWithinAt`,
     `omegaMajorana_cohomology_ne_zero` (`[ω_P] ≠ 0` in `DeRhamH1`), and
     `residue_at_infinity_sum_zero`.
5. **Exponential & Two-Sheet `ℤ₂` Monodromy**:
   - `exp_monodromy_majorana_period` connecting `Complex.isCoveringMap_exp.monodromy`
     along `P ∘ circleLoop` directly to `2 * π * I * ν`.
   - `twoSheetMonodromySign ν = exp ((1 / 2) * (2 * π * I * ν)) = (-1) ^ ν`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy

open Complex Filter MeasureTheory Metric Set Topology
open scoped BigOperators Interval Real

section DomainsAndStars

/-- Finite Majorana polynomial `a * ∏ m, (z - stars m)` determined by a leading
coefficient `a` and `r` celestial stars `stars : Fin r → ℂ`. -/
def majoranaStarPoly {r : ℕ} (a : ℂ) (stars : Fin r → ℂ) (z : ℂ) : ℂ :=
  a * ∏ m : Fin r, (z - stars m)

/-- The finite set of distinct star locations in `ℂ`. -/
def starFinset {r : ℕ} (stars : Fin r → ℂ) : Finset ℂ :=
  Finset.univ.image stars

/-- The punctured affine celestial plane `ℂ \ S`. -/
def puncturedPlane (S : Finset ℂ) : Set ℂ :=
  {z : ℂ | z ∉ S}

/-- The punctured Riemann sphere `ℂℙ¹ \ S` modeled on `Option ℂ` with `none = ∞`. -/
def puncturedRiemannSphere (S : Finset ℂ) : Set (Option ℂ) :=
  {p : Option ℂ | ∀ z ∈ S, p ≠ some z}

/-- The finite chart `(ℂℙ¹ \ S) \ {∞}` inside `Option ℂ`. -/
def puncturedRiemannSphereFinite (S : Finset ℂ) : Set (Option ℂ) :=
  puncturedRiemannSphere S \ {none}

@[simp]
theorem mem_puncturedPlane_iff (S : Finset ℂ) (z : ℂ) :
    z ∈ puncturedPlane S ↔ z ∉ S :=
  Iff.rfl

theorem mem_puncturedPlane_starFinset_iff {r : ℕ} (stars : Fin r → ℂ) (z : ℂ) :
    z ∈ puncturedPlane (starFinset stars) ↔ ∀ m : Fin r, z ≠ stars m := by
  simp [puncturedPlane, starFinset, eq_comm]

theorem isOpen_puncturedPlane (S : Finset ℂ) : IsOpen (puncturedPlane S) :=
  S.finite_toSet.isClosed.isOpen_compl

@[simp]
theorem none_mem_puncturedRiemannSphere (S : Finset ℂ) :
    none ∈ puncturedRiemannSphere S := by
  intro z _
  simp

theorem some_mem_puncturedRiemannSphereFinite_iff (S : Finset ℂ) (z : ℂ) :
    some z ∈ puncturedRiemannSphereFinite S ↔ z ∈ puncturedPlane S := by
  simp [puncturedRiemannSphereFinite, puncturedRiemannSphere, puncturedPlane]

theorem majoranaStarPoly_ne_zero {r : ℕ} {a : ℂ} (ha : a ≠ 0)
    (stars : Fin r → ℂ) {z : ℂ} (hz : ∀ m : Fin r, z ≠ stars m) :
    majoranaStarPoly a stars z ≠ 0 := by
  unfold majoranaStarPoly
  refine mul_ne_zero ha ?_
  rw [Finset.prod_ne_zero_iff]
  intro m _
  exact sub_ne_zero.mpr (hz m)

theorem majoranaStarPoly_ne_zero_on {r : ℕ} {a : ℂ} (ha : a ≠ 0)
    (stars : Fin r → ℂ) {z : ℂ} (hz : z ∈ puncturedPlane (starFinset stars)) :
    majoranaStarPoly a stars z ≠ 0 :=
  majoranaStarPoly_ne_zero ha stars ((mem_puncturedPlane_starFinset_iff stars z).mp hz)

theorem differentiableAt_majoranaStarPoly {r : ℕ} (a : ℂ) (stars : Fin r → ℂ) (z : ℂ) :
    DifferentiableAt ℂ (majoranaStarPoly a stars) z := by
  unfold majoranaStarPoly
  refine DifferentiableAt.const_mul ?_ a
  exact (HasDerivAt.fun_finsetProd fun m _ => (hasDerivAt_id z).sub_const (stars m)).differentiableAt

theorem differentiable_majoranaStarPoly {r : ℕ} (a : ℂ) (stars : Fin r → ℂ) :
    Differentiable ℂ (majoranaStarPoly a stars) :=
  fun z => differentiableAt_majoranaStarPoly a stars z

theorem majoranaStarPoly_const_smul {r : ℕ} (c a : ℂ) (stars : Fin r → ℂ) (z : ℂ) :
    majoranaStarPoly (c * a) stars z = c * majoranaStarPoly a stars z := by
  simp [majoranaStarPoly, mul_assoc]

end DomainsAndStars

section LogarithmicDerivative

/-- Projective `ℂ×`-scaling invariance of the logarithmic derivative. -/
theorem logDeriv_const_mul_invariant (f : ℂ → ℂ) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    logDeriv (fun w => c * f w) z = logDeriv f z :=
  logDeriv_const_mul z c hc

/-- Explicit partial-fraction formula for `logDeriv (majoranaStarPoly a stars)`
away from the stars. -/
theorem logDeriv_majoranaStarPoly {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (z : ℂ) (hz : ∀ m : Fin r, z ≠ stars m) :
    logDeriv (majoranaStarPoly a stars) z = ∑ m : Fin r, (z - stars m)⁻¹ := by
  have hmul :
      logDeriv (majoranaStarPoly a stars) z =
        logDeriv (fun w => ∏ m : Fin r, (w - stars m)) z := by
    unfold majoranaStarPoly
    exact logDeriv_const_mul z a ha
  rw [hmul]
  have hprod :
      (fun w => ∏ m : Fin r, (w - stars m)) = ∏ m : Fin r, fun w => w - stars m := by
    ext w
    simp
  rw [hprod, logDeriv_prod]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have hsub : logDeriv (fun w => w - stars m) z = 1 / (z - stars m) := by
      have hd : deriv (fun w : ℂ => w - stars m) z = 1 :=
        ((hasDerivAt_id z).sub_const (stars m)).deriv
      simp [logDeriv_apply, hd]
    rw [hsub, one_div]
  · intro m _
    exact sub_ne_zero.mpr (hz m)
  · intro m _
    exact differentiableAt_id.sub_const (stars m)

/-- The logarithmic derivative of `majoranaStarPoly` is differentiable on
`puncturedPlane (starFinset stars)`. -/
theorem differentiableOn_logDeriv_majoranaStarPoly {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) :
    DifferentiableOn ℂ (logDeriv (majoranaStarPoly a stars))
      (puncturedPlane (starFinset stars)) := by
  intro z hz
  have hz' : ∀ m : Fin r, z ≠ stars m :=
    (mem_puncturedPlane_starFinset_iff stars z).mp hz
  have hsum :
      DifferentiableAt ℂ (fun w => ∑ m : Fin r, (w - stars m)⁻¹) z := by
    refine DifferentiableAt.fun_sum fun m _ => ?_
    exact (differentiableAt_id.sub_const (stars m)).inv (sub_ne_zero.mpr (hz' m))
  have heq :
      logDeriv (majoranaStarPoly a stars) =ᶠ[𝓝 z]
        fun w => ∑ m : Fin r, (w - stars m)⁻¹ := by
    have hmem : puncturedPlane (starFinset stars) ∈ 𝓝 z :=
      (isOpen_puncturedPlane (starFinset stars)).mem_nhds hz
    refine eventually_of_mem hmem fun w hw => ?_
    exact logDeriv_majoranaStarPoly a ha stars w
      ((mem_puncturedPlane_starFinset_iff stars w).mp hw)
  exact (heq.differentiableAt_iff.mpr hsum).differentiableWithinAt

end LogarithmicDerivative

section DeRhamCohomology

/-- `ℝ`-linear embedding of complex coefficients into real `1`-forms on `ℂ`. -/
def realScalarOneFormLM : ℂ →ₗ[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℂ where
  toFun c := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    (c • ContinuousLinearMap.id ℝ ℂ)
  map_add' c₁ c₂ := by
    ext v
    simp
    ring
  map_smul' r c := by
    ext v
    simp
    ring

/-- Continuous `ℝ`-linear embedding of complex coefficients into real `1`-forms on `ℂ`. -/
def realScalarOneFormCLM : ℂ →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℂ where
  toLinearMap := realScalarOneFormLM
  cont := LinearMap.continuous_of_finiteDimensional realScalarOneFormLM

/-- `ℝ`-linear equivalence from `ℂ →L[ℝ] ℂ` to real `1`-forms on `ℂ`. -/
def ofSubsingletonOneFormLM : (ℂ →L[ℝ] ℂ) →ₗ[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℂ where
  toFun := ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
  map_add' f g := by ext v; simp
  map_smul' r f := by ext v; simp

/-- Continuous `ℝ`-linear map from `ℂ →L[ℝ] ℂ` to real `1`-forms on `ℂ`. -/
def ofSubsingletonOneFormCLM :
    (ℂ →L[ℝ] ℂ) →L[ℝ] ℂ [⋀^Fin 1]→L[ℝ] ℂ where
  toLinearMap := ofSubsingletonOneFormLM
  cont := LinearMap.continuous_of_finiteDimensional ofSubsingletonOneFormLM

/-- Embed a complex-valued function `f : ℂ → ℂ` as the real `1`-form `f(z) dz` on `ℂ`. -/
def holomorphicOneForm (f : ℂ → ℂ) (z : ℂ) : ℂ [⋀^Fin 1]→L[ℝ] ℂ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1)
    (f z • ContinuousLinearMap.id ℝ ℂ)

@[simp]
theorem holomorphicOneForm_apply (f : ℂ → ℂ) (z : ℂ) (v : Fin 1 → ℂ) :
    holomorphicOneForm f z v = f z * v 0 := by
  simp [holomorphicOneForm, smul_eq_mul]

theorem holomorphicOneForm_differentiableAt (f : ℂ → ℂ) (z : ℂ)
    (hf : DifferentiableAt ℝ f z) :
    DifferentiableAt ℝ (holomorphicOneForm f) z :=
  realScalarOneFormCLM.differentiableAt.comp z hf

theorem holomorphicOneForm_differentiableWithinAt (f : ℂ → ℂ) (s : Set ℂ) (z : ℂ)
    (hf : DifferentiableWithinAt ℝ f s z) :
    DifferentiableWithinAt ℝ (holomorphicOneForm f) s z :=
  realScalarOneFormCLM.differentiableAt.comp_differentiableWithinAt z hf

/-- **Cauchy–Riemann closedness**: any `ℂ`-differentiable `1`-form `f(z) dz` has
vanishing real exterior derivative `extDeriv (holomorphicOneForm f) z = 0`. -/
theorem holomorphicOneForm_closed (f : ℂ → ℂ) (z : ℂ) (hf : DifferentiableAt ℂ f z) :
    extDeriv (holomorphicOneForm f) z = 0 := by
  have hform : DifferentiableAt ℝ (holomorphicOneForm f) z :=
    holomorphicOneForm_differentiableAt f z (hf.restrictScalars ℝ)
  ext v
  rw [extDeriv_apply hform v, Fin.sum_univ_two]
  rw [Fin.removeNth_zero, show (1 : Fin 2) = Fin.last 1 by rfl, Fin.removeNth_last]
  have hf_fderiv :
      HasFDerivAt f
        ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f z)).restrictScalars ℝ) z :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h_eval : ∀ w u : ℂ,
      fderiv ℝ (fun x => f x * w) z u = w * (u * deriv f z) := by
    intro w u
    rw [fderiv_mul_const (hf.restrictScalars ℝ) w, hf_fderiv.fderiv]
    simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have htail :
      (fun x => holomorphicOneForm f x (Fin.tail v)) = fun x => f x * v 1 := by
    ext x
    simp [Fin.tail]
  have hinit :
      (fun x => holomorphicOneForm f x (Fin.init v)) = fun x => f x * v 0 := by
    ext x
    simp [Fin.init]
  rw [htail, hinit]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_last, pow_one, neg_smul,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  change (fderiv ℝ (fun x => f x * v 1) z) (v 0) -
      (fderiv ℝ (fun x => f x * v 0) z) (v 1) = 0
  rw [h_eval (v 1) (v 0), h_eval (v 0) (v 1)]
  ring

theorem holomorphicOneForm_extDerivWithin_eq_zero (f : ℂ → ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) {z : ℂ} (hz : z ∈ U) :
    extDerivWithin (holomorphicOneForm f) U z = 0 := by
  have h_eq : extDerivWithin (holomorphicOneForm f) U z = extDeriv (holomorphicOneForm f) z := by
    simp only [extDerivWithin, extDeriv, fderivWithin_of_isOpen hU hz]
  rw [h_eq]
  exact holomorphicOneForm_closed f z (hf.differentiableAt (hU.mem_nhds hz))

instance (priority := 200) instIsTopologicalAddGroupComplex : IsTopologicalAddGroup ℂ where
  continuous_add := by
    let instSN : SeminormedAddCommGroup ℂ :=
      @NonUnitalSeminormedRing.toSeminormedAddCommGroup ℂ
        (@SeminormedRing.toNonUnitalSeminormedRing ℂ
          Complex.instNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing)
    exact @ContinuousAdd.continuous_add ℂ _ _
      (@IsTopologicalAddGroup.toContinuousAdd ℂ _ _
        (@SeminormedAddCommGroup.toIsTopologicalAddGroup ℂ instSN))
  continuous_neg := by
    let instSN : SeminormedAddCommGroup ℂ :=
      @NonUnitalSeminormedRing.toSeminormedAddCommGroup ℂ
        (@SeminormedRing.toNonUnitalSeminormedRing ℂ
          Complex.instNormedField.toNormedCommRing.toSeminormedCommRing.toSeminormedRing)
    exact @ContinuousNeg.continuous_neg ℂ _ _
      (@IsTopologicalAddGroup.toContinuousNeg ℂ _ _
        (@SeminormedAddCommGroup.toIsTopologicalAddGroup ℂ instSN))

/-- Submodule of closed `1`-forms on an open subset `U ⊆ ℂ` over `ℂ`. -/
def ClosedOneForm (U : Set ℂ) (hU : IsOpen U) :
    Submodule ℂ (ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℂ) where
  carrier := {ω | DifferentiableOn ℝ ω U ∧ ∀ z ∈ U, extDerivWithin ω U z = 0}
  zero_mem' := by
    refine ⟨differentiableOn_const 0, fun z _ => ?_⟩
    ext v
    simp [extDerivWithin, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  add_mem' := by
    intro ω₁ ω₂ h₁ h₂
    refine ⟨h₁.1.add h₂.1, fun z hz => ?_⟩
    rw [extDerivWithin_add (hU.uniqueDiffWithinAt hz) (h₁.1 z hz) (h₂.1 z hz),
      h₁.2 z hz, h₂.2 z hz, add_zero]
  smul_mem' := by
    intro c ω hω
    constructor
    · exact hω.1.const_smul c
    · intro z hz
      have huniq : UniqueDiffWithinAt ℝ U z := hU.uniqueDiffWithinAt hz
      have hfd : fderivWithin ℝ (c • ω) U z = c • fderivWithin ℝ ω U z :=
        fderivWithin_const_smul huniq (hω.1 z hz) c
      have h_alt := ContinuousAlternatingMap.alternatizeUncurryFin_smul
        (𝕜 := ℝ) (E := ℂ) (F := ℂ) (S := ℂ) c (fderivWithin ℝ ω U z)
      have h_ext : extDerivWithin (c • ω) U z = c • extDerivWithin ω U z := by
        unfold extDerivWithin
        rw [hfd, h_alt]
      rw [h_ext, hω.2 z hz, smul_zero]

@[reducible] instance (priority := 200) instAddCommMonoidClosedOneForm (U : Set ℂ) (hU : IsOpen U) :
    AddCommMonoid (ClosedOneForm U hU) :=
  (Submodule.addCommGroup (ClosedOneForm U hU)).toAddCommMonoid

instance (priority := 200) instModuleClosedOneForm (U : Set ℂ) (hU : IsOpen U) :
    Module ℂ (ClosedOneForm U hU) where
  smul c ω := ⟨c • ω.1, (ClosedOneForm U hU).smul_mem c ω.2⟩
  one_smul x := Subtype.ext (one_smul ℂ x.1)
  mul_smul a b x := Subtype.ext (mul_smul a b x.1)
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a x y := Subtype.ext (smul_add a x.1 y.1)
  add_smul a b x := Subtype.ext (add_smul a b x.1)
  zero_smul x := Subtype.ext (zero_smul ℂ x.1)

/-- Submodule of exact `1`-forms `d g` (`g : C²(U, ℂ)`) inside `ClosedOneForm U hU`. -/
def ExactOneForm (U : Set ℂ) (hU : IsOpen U) :
    Submodule ℂ (ClosedOneForm U hU) where
  carrier :=
    {ω | ∃ g : ℂ → ℂ, ContDiffOn ℝ 2 g U ∧
      ∀ z ∈ U, ω.1 z = ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ g z)}
  zero_mem' := by
    refine ⟨fun _ => 0, contDiffOn_const, fun z _ => ?_⟩
    ext v
    simp
  add_mem' := by
    intro ω₁ ω₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨g₁ + g₂, hg₁.add hg₂, fun z hz => ?_⟩
    have hd₁ : DifferentiableAt ℝ g₁ z :=
      (hg₁.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hd₂ : DifferentiableAt ℝ g₂ z :=
      (hg₂.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    rw [Submodule.coe_add, Pi.add_apply, h₁ z hz, h₂ z hz, fderiv_add hd₁ hd₂]
    ext v
    simp
  smul_mem' := by
    intro c ω ⟨g, hg, hω⟩
    refine ⟨fun z => c • g z, hg.const_smul c, fun z hz => ?_⟩
    have hd : DifferentiableAt ℝ g z :=
      (hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hsmul : (c • ω).1 = c • ω.1 := rfl
    rw [hsmul, Pi.smul_apply, hω z hz]
    change c • ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ g z) =
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ (c • g) z)
    rw [fderiv_const_smul hd]
    ext v
    simp

/-- Helper certifying that any `C²` exact `1`-form `d g` on an open set `U` belongs to
`ClosedOneForm U hU`, via `extDerivWithin_extDerivWithin_apply`. -/
def exactPotentialToClosedOneForm {U : Set ℂ} (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : ContDiffOn ℝ 2 g U) : ClosedOneForm U hU :=
  ⟨fun z => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ g z), by
    have hfd_diff : DifferentiableOn ℝ (fderiv ℝ g) U :=
      (hg.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
        (by norm_num)
    refine ⟨?_, ?_⟩
    · exact ofSubsingletonOneFormCLM.differentiable.comp_differentiableOn hfd_diff
    · intro z hz
      let g₀ : ℂ → ℂ [⋀^Fin 0]→L[ℝ] ℂ :=
        fun x => ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (g x)
      have hg₀ : ContDiffOn ℝ 2 g₀ U :=
        (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℂ (Fin 0)).toContinuousLinearMap.contDiff.comp_contDiffOn
          hg
      have h_eqOn :
          Set.EqOn (fun x => ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℂ (0 : Fin 1) (fderiv ℝ g x))
            (extDerivWithin g₀ U) U := by
        intro x hx
        rw [extDerivWithin_constOfIsEmpty g (hU.uniqueDiffWithinAt hx), fderivWithin_of_isOpen hU hx]
      rw [extDerivWithin_congr' h_eqOn hz]
      refine extDerivWithin_extDerivWithin_apply (hg₀.contDiffWithinAt hz) ?_ hU.uniqueDiffOn ?_ hz
      · norm_num
      · rw [hU.interior_eq]
        exact subset_closure hz⟩

/-- The `C²` potential `1`-form `exactPotentialToClosedOneForm hU g hg` lies in
`ExactOneForm U hU`. -/
theorem exactPotentialToClosedOneForm_mem_exactOneForm {U : Set ℂ} (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : ContDiffOn ℝ 2 g U) :
    exactPotentialToClosedOneForm hU g hg ∈ ExactOneForm U hU :=
  ⟨g, hg, fun _ _ => rfl⟩

/-- First de Rham cohomology group `H¹_dR(U; ℂ)` of an open subset `U ⊆ ℂ`. -/
abbrev DeRhamH1 (U : Set ℂ) (hU : IsOpen U) : Type :=
  ClosedOneForm U hU ⧸ ExactOneForm U hU

/-- The logarithmic `1`-form `ω_P = (P'/P) dz` packaged as an element of
`ClosedOneForm (puncturedPlane (starFinset stars))`. -/
def omegaMajorana {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ) :
    ClosedOneForm (puncturedPlane (starFinset stars)) (isOpen_puncturedPlane (starFinset stars)) :=
  ⟨holomorphicOneForm (logDeriv (majoranaStarPoly a stars)),
    fun _ hz =>
      holomorphicOneForm_differentiableWithinAt _ _ _
        ((differentiableOn_logDeriv_majoranaStarPoly a ha stars _ hz).restrictScalars ℝ),
    fun _ hz =>
      holomorphicOneForm_extDerivWithin_eq_zero _ (isOpen_puncturedPlane (starFinset stars))
        (differentiableOn_logDeriv_majoranaStarPoly a ha stars) hz⟩

/-- The de Rham cohomology class `[ω_P] ∈ H¹_dR(ℂ \ Stars(P); ℂ)`. -/
def omegaMajoranaClass {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ) :
    DeRhamH1 (puncturedPlane (starFinset stars)) (isOpen_puncturedPlane (starFinset stars)) :=
  Submodule.Quotient.mk (omegaMajorana a ha stars)

end DeRhamCohomology

section LocalExactnessAndPeriods

open Classical in
/-- On any open disc `Metric.ball c R ⊆ puncturedPlane (starFinset stars)`,
`logDeriv (majoranaStarPoly a stars)` admits a local holomorphic primitive. -/
theorem logDeriv_majoranaStarPoly_isExactOn_ball {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (c : ℂ) (R : ℝ)
    (hball : Metric.ball c R ⊆ puncturedPlane (starFinset stars)) :
    Complex.IsExactOn (logDeriv (majoranaStarPoly a stars)) (Metric.ball c R) :=
  ((differentiableOn_logDeriv_majoranaStarPoly a ha stars).mono hball).isExactOn_ball

/-- On any open simply connected subset `V ⊆ puncturedPlane (starFinset stars)`,
`majoranaStarPoly a stars` admits a continuous logarithm branch `exp ∘ f = P`. -/
theorem majoranaStarPoly_exists_logBranch_on_simplyConnected {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) {V : Set ℂ} (hVc : IsSimplyConnected V) (hVo : IsOpen V)
    (hV : V ⊆ puncturedPlane (starFinset stars)) :
    ∃ f : ℂ → ℂ, ContinuousOn f V ∧ EqOn (Complex.exp ∘ f) (majoranaStarPoly a stars) V := by
  refine Complex.exists_continuousOn_eqOn_exp_comp hVc hVo
    (differentiable_majoranaStarPoly a stars).continuous.continuousOn ?_
  rintro ⟨z, hzV, hPz⟩
  exact majoranaStarPoly_ne_zero_on ha stars (hV hzV) hPz

open Classical in
/-- Circle integral of `logDeriv (majoranaStarPoly a stars)` along a circle `C(c, R)`
avoiding all stars equals `2πi` times the number of enclosed stars (counted with multiplicity). -/
theorem circleIntegral_logDeriv_majoranaStarPoly {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R) :
    (∮ z in C(c, R), logDeriv (majoranaStarPoly a stars) z) =
      2 * Real.pi * Complex.I *
        ((Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card : ℂ) := by
  have hcongr :
      (∮ z in C(c, R), logDeriv (majoranaStarPoly a stars) z) =
        ∮ z in C(c, R), ∑ m : Fin r, (z - stars m)⁻¹ := by
    refine circleIntegral.integral_congr hR fun z hz => ?_
    refine logDeriv_majoranaStarPoly a ha stars z fun m hm => ?_
    exact havoid m (hm ▸ hz)
  rw [hcongr, circleIntegral.integral_fun_sum]
  · have hterm : ∀ m : Fin r,
        (∮ z in C(c, R), (z - stars m)⁻¹) =
          if stars m ∈ Metric.ball c R then 2 * Real.pi * Complex.I else 0 := by
      intro m
      by_cases hm : stars m ∈ Metric.ball c R
      · simp [hm]
        exact circleIntegral.integral_sub_inv_of_mem_ball hm
      · simp [hm]
        have hnot_closed : stars m ∉ Metric.closedBall c R := by
          intro hcl
          rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hcl) with hlt | heq
          · exact hm (Metric.mem_ball.mpr hlt)
          · exact havoid m (Metric.mem_sphere.mpr heq)
        have hdiff : DiffContOnCl ℂ (fun z : ℂ => (z - stars m)⁻¹) (Metric.ball c R) := by
          have hsub : DifferentiableOn ℂ (fun z : ℂ => (z - stars m)⁻¹) (Metric.closedBall c R) := by
            intro z hz
            have hne : z - stars m ≠ 0 := sub_ne_zero.mpr fun h => hnot_closed (h ▸ hz)
            exact ((differentiableAt_id.sub_const (stars m)).inv hne).differentiableWithinAt
          exact (hsub.mono Metric.closure_ball_subset_closedBall).diffContOnCl
        exact hdiff.circleIntegral_eq_zero hR
    simp_rw [hterm]
    have hsum_ite :
        (∑ m : Fin r, if stars m ∈ Metric.ball c R then (2 * Real.pi * Complex.I : ℂ) else 0) =
          (2 * Real.pi * Complex.I) *
            ∑ m : Fin r, if stars m ∈ Metric.ball c R then (1 : ℂ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    rw [hsum_ite, Finset.sum_boole]
  · intro m _
    rw [circleIntegrable_sub_inv_iff, abs_of_nonneg hR]
    exact Or.inr (havoid m)

/-- Pairing `holomorphicOneForm f` against the tangent vector of `circleMap c R`
reproduces the Mathlib `circleIntegral`. -/
theorem holomorphicOneForm_circle_integral_eq (f : ℂ → ℂ) (c : ℂ) (R : ℝ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        (holomorphicOneForm f (circleMap c R θ)) ![deriv (circleMap c R) θ]) =
      ∮ z in C(c, R), f z := by
  refine intervalIntegral.integral_congr fun θ _ => ?_
  simp [holomorphicOneForm_apply, smul_eq_mul, mul_comm]

/-- **Real-$C^2$ chain-rule vanishing lemma**: any exact `1`-form `ω ∈ ExactOneForm U hU`
has vanishing integral around any circle `sphere c |R| ⊆ U`. -/
theorem exactOneForm_circle_integral_zero {U : Set ℂ} {hU : IsOpen U}
    {ω : ClosedOneForm U hU} (hω : ω ∈ ExactOneForm U hU)
    (c : ℂ) (R : ℝ) (hsphere : Metric.sphere c |R| ⊆ U) :
    (∫ θ in (0 : ℝ)..2 * Real.pi, (ω.1 (circleMap c R θ)) ![deriv (circleMap c R) θ]) = 0 := by
  rcases hω with ⟨g, hg, hg_eq⟩
  have hderiv : ∀ θ : ℝ,
      HasDerivAt (fun t => g (circleMap c R t))
        ((ω.1 (circleMap c R θ)) ![deriv (circleMap c R) θ]) θ := by
    intro θ
    have hz : circleMap c R θ ∈ U := hsphere (circleMap_mem_sphere' c R θ)
    have hdg : DifferentiableAt ℝ g (circleMap c R θ) :=
      (hg.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hz)
    have hcomp := hdg.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_circleMap c R θ)
    rw [← deriv_circleMap c R θ] at hcomp
    have hval :
        (ω.1 (circleMap c R θ)) ![deriv (circleMap c R) θ] =
          (fderiv ℝ g (circleMap c R θ)) (deriv (circleMap c R) θ) := by
      rw [hg_eq (circleMap c R θ) hz]
      simp
    rwa [← hval] at hcomp
  have hint :
      IntervalIntegrable
        (fun θ => (ω.1 (circleMap c R θ)) ![deriv (circleMap c R) θ]) volume 0 (2 * Real.pi) := by
    have hcont_fd : Continuous (fun θ => fderiv ℝ g (circleMap c R θ)) := by
      have hfd_cont : ContinuousOn (fderiv ℝ g) U :=
        (hg.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuousOn
      exact hfd_cont.comp_continuous (continuous_circleMap c R) fun θ =>
        hsphere (circleMap_mem_sphere' c R θ)
    have hcont_deriv : Continuous (deriv (circleMap c R)) := by
      have hfun : deriv (circleMap c R) = fun θ => circleMap 0 R θ * Complex.I :=
        funext (deriv_circleMap c R)
      rw [hfun]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hcont_eval :
        Continuous (fun θ => (fderiv ℝ g (circleMap c R θ)) (deriv (circleMap c R) θ)) :=
      hcont_fd.clm_apply hcont_deriv
    have heq_eval :
        (fun θ => (ω.1 (circleMap c R θ)) ![deriv (circleMap c R) θ]) =
          fun θ => (fderiv ℝ g (circleMap c R θ)) (deriv (circleMap c R) θ) := by
      ext θ
      have hz : circleMap c R θ ∈ U := hsphere (circleMap_mem_sphere' c R θ)
      rw [hg_eq (circleMap c R θ) hz]
      simp
    rw [heq_eval]
    exact hcont_eval.intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint]
  have hper : circleMap c R (2 * Real.pi) = circleMap c R 0 := by
    simpa [zero_add] using (periodic_circleMap c R (0 : ℝ))
  rw [hper, sub_self]

open Classical in
/-- Obstruction to holomorphic exactness via `circleIntegral.integral_eq_zero_of_hasDerivWithinAt`:
if a circle `C(c, R)` in `puncturedPlane (starFinset stars)` encloses at least one star,
`logDeriv (majoranaStarPoly a stars)` cannot have a global holomorphic primitive on
`puncturedPlane (starFinset stars)`. -/
theorem logDeriv_not_isExactOn_of_isolated_star {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R)
    (henclosed : 0 < (Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card) :
    ¬ Complex.IsExactOn (logDeriv (majoranaStarPoly a stars))
      (puncturedPlane (starFinset stars)) := by
  rintro ⟨g, hg⟩
  have hzero : (∮ z in C(c, R), logDeriv (majoranaStarPoly a stars) z) = 0 := by
    refine circleIntegral.integral_eq_zero_of_hasDerivWithinAt (f := g) hR.le fun z hz => ?_
    have hz_mem : z ∈ puncturedPlane (starFinset stars) := by
      rw [mem_puncturedPlane_starFinset_iff]
      intro m hzm
      exact havoid m (hzm ▸ hz)
    exact (hg z hz_mem).hasDerivWithinAt
  rw [circleIntegral_logDeriv_majoranaStarPoly a ha stars c hR.le havoid] at hzero
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcard : ((Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr henclosed.ne'
  exact mul_ne_zero hpi hcard hzero

open Classical in
/-- Non-triviality of `[ω_P]` in `DeRhamH1 (puncturedPlane (starFinset stars))` whenever
a circle avoiding the stars encloses at least one star. -/
theorem omegaMajorana_cohomology_ne_zero_of_circle {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (c : ℂ) {R : ℝ} (hR : 0 < R)
    (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R)
    (henclosed : 0 < (Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card) :
    omegaMajoranaClass a ha stars ≠ 0 := by
  intro hzero
  rw [omegaMajoranaClass, Submodule.Quotient.mk_eq_zero] at hzero
  have hsphere :
      Metric.sphere c |R| ⊆ puncturedPlane (starFinset stars) := by
    intro z hz
    rw [abs_of_pos hR] at hz
    rw [mem_puncturedPlane_starFinset_iff]
    intro m hzm
    exact havoid m (hzm ▸ hz)
  have hint0 := exactOneForm_circle_integral_zero hzero c R hsphere
  change (∫ θ in (0 : ℝ)..2 * Real.pi,
      (holomorphicOneForm (logDeriv (majoranaStarPoly a stars)) (circleMap c R θ))
        ![deriv (circleMap c R) θ]) = 0 at hint0
  rw [holomorphicOneForm_circle_integral_eq,
    circleIntegral_logDeriv_majoranaStarPoly a ha stars c hR.le havoid] at hint0
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hcard : ((Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr henclosed.ne'
  exact mul_ne_zero hpi hcard hint0

open Classical in
/-- Existence of an isolating circle around any star `stars m₀` separating it from all
other distinct star locations. -/
theorem exists_isolating_circle_around_star {r : ℕ} (stars : Fin r → ℂ) (m₀ : Fin r) :
    ∃ R : ℝ, 0 < R ∧ (∀ m : Fin r, stars m ∉ Metric.sphere (stars m₀) R) ∧
      0 < (Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball (stars m₀) R)).card := by
  let D : Finset ℝ :=
    (Finset.univ.filter (fun m : Fin r => stars m ≠ stars m₀)).image
      (fun m => dist (stars m) (stars m₀))
  by_cases hD : D.Nonempty
  · have hmin_pos : 0 < D.min' hD := by
      obtain ⟨k, hk, hdist⟩ := Finset.mem_image.mp (D.min'_mem hD)
      rw [← hdist]
      exact dist_pos.mpr (Finset.mem_filter.mp hk).2
    refine ⟨D.min' hD / 2, by linarith, ?_, ?_⟩
    · intro m hm_sph
      rw [Metric.mem_sphere] at hm_sph
      by_cases heq : stars m = stars m₀
      · rw [heq, dist_self] at hm_sph
        linarith
      · have hmemD : dist (stars m) (stars m₀) ∈ D :=
          Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, heq⟩, rfl⟩
        have hle : D.min' hD ≤ dist (stars m) (stars m₀) := D.min'_le _ hmemD
        linarith
    · refine Finset.card_pos.mpr ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, ?_⟩⟩
      rw [Metric.mem_ball, dist_self]
      linarith
  · refine ⟨1, zero_lt_one, ?_, ?_⟩
    · intro m hm_sph
      rw [Metric.mem_sphere] at hm_sph
      have heq : stars m = stars m₀ := by
        by_contra hne
        exact hD ⟨dist (stars m) (stars m₀),
          Finset.mem_image.mpr ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hne⟩, rfl⟩⟩
      rw [heq, dist_self] at hm_sph
      norm_num at hm_sph
    · refine Finset.card_pos.mpr ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, ?_⟩⟩
      simp

/-- Every non-constant Majorana polynomial (`a ≠ 0`, `0 < r`) has nontrivial de Rham
cohomology class `[ω_P] ≠ 0` in `DeRhamH1 (puncturedPlane (starFinset stars))`. -/
theorem omegaMajorana_cohomology_ne_zero {r : ℕ} (hr : 0 < r) (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) :
    omegaMajoranaClass a ha stars ≠ 0 := by
  let m₀ : Fin r := ⟨0, hr⟩
  obtain ⟨R, hR, havoid, henclosed⟩ := exists_isolating_circle_around_star stars m₀
  exact omegaMajorana_cohomology_ne_zero_of_circle a ha stars (stars m₀) hR havoid henclosed

end LocalExactnessAndPeriods

section ResidueAtInfinity

open Classical in
/-- Multiplicity of a finite star `p ∈ ℂ` in `stars : Fin r → ℂ`. -/
def starMultiplicity {r : ℕ} (stars : Fin r → ℂ) (p : ℂ) : ℕ :=
  (Finset.univ.filter (fun m : Fin r => stars m = p)).card

/-- Pullback of `logDeriv (majoranaStarPoly a stars) z dz` under the inversion chart
`z = w⁻¹` (`dz = -w⁻² dw`). -/
def logDerivPullbackInf {r : ℕ} (a : ℂ) (stars : Fin r → ℂ) (w : ℂ) : ℂ :=
  -(w ^ (-2 : ℤ)) * logDeriv (majoranaStarPoly a stars) w⁻¹

theorem logDerivPullbackInf_eq_laurent {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) {w : ℂ} (hw : w ≠ 0) (hw_avoid : ∀ m : Fin r, w⁻¹ ≠ stars m) :
    logDerivPullbackInf a stars w =
      -(r : ℂ) * w⁻¹ - ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹ := by
  unfold logDerivPullbackInf
  rw [logDeriv_majoranaStarPoly a ha stars w⁻¹ hw_avoid, Finset.mul_sum]
  have hterm : ∀ m : Fin r,
      -(w ^ (-2 : ℤ)) * (w⁻¹ - stars m)⁻¹ = -w⁻¹ - stars m * (1 - stars m * w)⁻¹ := by
    intro m
    have hsub : w⁻¹ - stars m ≠ 0 := sub_ne_zero.mpr (hw_avoid m)
    have h1 : 1 - stars m * w ≠ 0 := by
      intro h0
      apply hsub
      have hmul : w⁻¹ * (1 - stars m * w) = w⁻¹ - stars m := by
        field_simp [hw]
      rw [h0, mul_zero] at hmul
      exact hmul.symm
    have h1' : 1 - w * stars m ≠ 0 := by simpa [mul_comm] using h1
    have hw2 : w ^ (-2 : ℤ) = (w ^ 2)⁻¹ := by simp [zpow_neg]
    rw [hw2]
    field_simp [hw, hsub, h1, h1']
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

open Classical in
/-- Local residue of `logDeriv (majoranaStarPoly a stars)` at `p` equals
`starMultiplicity stars p`. -/
theorem tendsto_mul_logDeriv_at_star {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) (p : ℂ) :
    Tendsto (fun z => (z - p) * logDeriv (majoranaStarPoly a stars) z)
      (𝓝[≠] p) (𝓝 (starMultiplicity stars p : ℂ)) := by
  have h_ev :
      (fun z => (z - p) * logDeriv (majoranaStarPoly a stars) z) =ᶠ[𝓝[≠] p]
        fun z => (starMultiplicity stars p : ℂ) +
          ∑ m ∈ Finset.univ.filter (fun m : Fin r => stars m ≠ p), (z - p) * (z - stars m)⁻¹ := by
    have hopen : IsOpen (puncturedPlane ((starFinset stars).erase p)) :=
      isOpen_puncturedPlane _
    have hp_mem : p ∈ puncturedPlane ((starFinset stars).erase p) := by
      simp [puncturedPlane]
    have hnhds : puncturedPlane ((starFinset stars).erase p) \ {p} ∈ 𝓝[≠] p :=
      mem_nhdsWithin.mpr ⟨puncturedPlane ((starFinset stars).erase p), hopen, hp_mem,
        fun _ hx => ⟨hx.1, hx.2⟩⟩
    refine eventually_of_mem hnhds fun z ⟨hz_erase, hz_ne⟩ => ?_
    dsimp only
    have hz_all : ∀ m : Fin r, z ≠ stars m := by
      intro m hzm
      by_cases hmp : stars m = p
      · exact hz_ne (hzm.trans hmp)
      · exact hz_erase (hzm ▸ Finset.mem_erase.mpr
          ⟨hmp, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩⟩)
    rw [logDeriv_majoranaStarPoly a ha stars z hz_all, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Fin r => stars m = p)]
    congr 1
    · have hconst : ∀ m ∈ Finset.univ.filter (fun m : Fin r => stars m = p),
          (z - p) * (z - stars m)⁻¹ = 1 := by
        intro m hm
        have hmp : stars m = p := (Finset.mem_filter.mp hm).2
        rw [hmp, mul_inv_cancel₀ (sub_ne_zero.mpr hz_ne)]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, starMultiplicity]
  refine Tendsto.congr' h_ev.symm ?_
  have hsum_tendsto :
      Tendsto
        (fun z => ∑ m ∈ Finset.univ.filter (fun m : Fin r => stars m ≠ p),
          (z - p) * (z - stars m)⁻¹)
        (𝓝[≠] p) (𝓝 0) := by
    have hcont :
        ContinuousAt
          (fun z => ∑ m ∈ Finset.univ.filter (fun m : Fin r => stars m ≠ p),
            (z - p) * (z - stars m)⁻¹) p := by
      refine tendsto_finsetSum _ fun m hm => ?_
      have hmp : stars m ≠ p := (Finset.mem_filter.mp hm).2
      refine ContinuousAt.mul (continuousAt_id.sub continuousAt_const) ?_
      exact (continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hmp.symm)
    have hval :
        (∑ m ∈ Finset.univ.filter (fun m : Fin r => stars m ≠ p),
          (p - p) * (p - stars m)⁻¹) = 0 := by
      simp
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  simpa using tendsto_const_nhds.add hsum_tendsto

/-- Residue of `ω_P` at `∞` (`w = 0` in `z = w⁻¹`) equals `-r`. -/
theorem tendsto_mul_logDerivPullbackInf {r : ℕ} (a : ℂ) (ha : a ≠ 0)
    (stars : Fin r → ℂ) :
    Tendsto (fun w => w * logDerivPullbackInf a stars w) (𝓝[≠] 0) (𝓝 (-(r : ℂ))) := by
  have h_ev :
      (fun w => w * logDerivPullbackInf a stars w) =ᶠ[𝓝[≠] 0]
        fun w => -(r : ℂ) - w * ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹ := by
    let S_inv : Finset ℂ := Finset.univ.image (fun m : Fin r => (stars m)⁻¹)
    have h0_mem : (0 : ℂ) ∈ puncturedPlane (S_inv.erase 0) := by
      simp [puncturedPlane]
    have hnhds : puncturedPlane (S_inv.erase 0) \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      mem_nhdsWithin.mpr ⟨puncturedPlane (S_inv.erase 0), isOpen_puncturedPlane _, h0_mem,
        fun _ hx => ⟨hx.1, hx.2⟩⟩
    refine eventually_of_mem hnhds fun w ⟨hw_erase, hw_ne⟩ => ?_
    dsimp only
    have hw_avoid : ∀ m : Fin r, w⁻¹ ≠ stars m := by
      intro m hwm
      have hwinv : w = (stars m)⁻¹ := by
        calc w = (w⁻¹)⁻¹ := (inv_inv w).symm
          _ = (stars m)⁻¹ := congrArg Inv.inv hwm
      exact hw_erase (Finset.mem_erase.mpr
        ⟨hwinv ▸ hw_ne, Finset.mem_image.mpr ⟨m, Finset.mem_univ m, hwinv.symm⟩⟩)
    rw [logDerivPullbackInf_eq_laurent a ha stars hw_ne hw_avoid]
    calc w * (-(r : ℂ) * w⁻¹ - ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹)
        = -(r : ℂ) * (w * w⁻¹) - w * ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹ := by ring
      _ = -(r : ℂ) - w * ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹ := by
          rw [mul_inv_cancel₀ hw_ne, mul_one]
  refine Tendsto.congr' h_ev.symm ?_
  have hcont :
      ContinuousAt (fun w : ℂ => -(r : ℂ) - w * ∑ m : Fin r, stars m * (1 - stars m * w)⁻¹) 0 := by
    refine continuousAt_const.sub (continuousAt_id.mul ?_)
    refine tendsto_finsetSum _ fun m _ => ?_
    refine continuousAt_const.mul ?_
    refine (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).inv₀ ?_
    simp
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Global `ℂℙ¹` residue sum theorem**: the sum of all finite star multiplicities
(residues of `ω_P` at finite stars) plus the residue `-r` at `∞` vanishes. -/
theorem residue_at_infinity_sum_zero {r : ℕ} (stars : Fin r → ℂ) :
    (∑ p ∈ starFinset stars, (starMultiplicity stars p : ℂ)) + (-(r : ℂ)) = 0 := by
  have hcard : ∑ p ∈ starFinset stars, starMultiplicity stars p = r := by
    have hsum := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
      (t := starFinset stars) (f := stars) (fun m _ => Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    exact hsum.symm
  have hcast : (∑ p ∈ starFinset stars, (starMultiplicity stars p : ℂ)) = (r : ℂ) := by
    exact_mod_cast hcard
  rw [hcast, add_neg_cancel]

end ResidueAtInfinity

section ExponentialAndTwoSheetMonodromy

/-- Unit-interval parameterization of the circle `C(c, R)` starting at `c + R`. -/
def circleLoop {r : ℕ} (stars : Fin r → ℂ) (c : ℂ) (R : ℝ)
    (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c |R|) :
    Path (⟨c + R, by
      rw [mem_puncturedPlane_starFinset_iff]
      intro m hm
      have h0 : circleMap c R 0 ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R 0
      simp only [circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
      exact havoid m (hm ▸ h0)⟩ :
        puncturedPlane (starFinset stars))
      (⟨c + R, by
      rw [mem_puncturedPlane_starFinset_iff]
      intro m hm
      have h0 : circleMap c R 0 ∈ Metric.sphere c |R| := circleMap_mem_sphere' c R 0
      simp only [circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
      exact havoid m (hm ▸ h0)⟩) where
  toFun t := ⟨circleMap c R (2 * Real.pi * (t : ℝ)), by
    rw [mem_puncturedPlane_starFinset_iff]
    intro m hm
    exact havoid m (hm ▸ circleMap_mem_sphere' c R (2 * Real.pi * (t : ℝ)))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (continuous_circleMap c R).comp (continuous_const.mul continuous_subtype_val)
  source' := by
    ext
    simp [circleMap]
  target' := by
    ext
    simp [circleMap, Complex.exp_two_pi_mul_I]

/-- Image of a loop in `puncturedPlane (starFinset stars)` as a loop in `ℂ \ {0}`
under `majoranaStarPoly a stars`. -/
def majoranaImageLoop {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    {z₀ : puncturedPlane (starFinset stars)} (γ : Path z₀ z₀) :
    Path
      (⟨majoranaStarPoly a stars z₀.1, majoranaStarPoly_ne_zero_on ha stars z₀.2⟩ :
        {w : ℂ // w ≠ 0})
      ⟨majoranaStarPoly a stars z₀.1, majoranaStarPoly_ne_zero_on ha stars z₀.2⟩ where
  toFun t := ⟨majoranaStarPoly a stars (γ t).1, majoranaStarPoly_ne_zero_on ha stars (γ t).2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact (differentiable_majoranaStarPoly a stars).continuous.comp
      (continuous_subtype_val.comp γ.continuous)
  source' := by
    ext
    simp [γ.source]
  target' := by
    ext
    simp [γ.target]

/-- **General exponential monodromy quantization**: for any loop `γ` in
`puncturedPlane (starFinset stars)`, `Complex.isCoveringMap_exp.monodromy` along
`majoranaStarPoly a stars ∘ γ` shifts any exponential fiber point `W` by `2πi k`
for some `k : ℤ`. -/
theorem exp_monodromy_loop_shift {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    {z₀ : puncturedPlane (starFinset stars)} (γ : Path z₀ z₀)
    (W : (fun w : ℂ => (⟨Complex.exp w, Complex.exp_ne_zero w⟩ : {w : ℂ // w ≠ 0})) ⁻¹'
      {⟨majoranaStarPoly a stars z₀.1, majoranaStarPoly_ne_zero_on ha stars z₀.2⟩}) :
    ∃ k : ℤ,
      (Complex.isCoveringMap_exp.monodromy (Path.Homotopic.Quotient.mk (majoranaImageLoop a ha stars γ)) W : ℂ) =
        (W : ℂ) + k * (2 * Real.pi * Complex.I) := by
  let W' :=
    Complex.isCoveringMap_exp.monodromy (Path.Homotopic.Quotient.mk (majoranaImageLoop a ha stars γ)) W
  have h_exp : Complex.exp (W' : ℂ) = Complex.exp (W : ℂ) := by
    have h1 : (⟨Complex.exp (W' : ℂ), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) =
        ⟨majoranaStarPoly a stars z₀.1, majoranaStarPoly_ne_zero_on ha stars z₀.2⟩ := W'.2
    have h2 : (⟨Complex.exp (W : ℂ), Complex.exp_ne_zero _⟩ : {w : ℂ // w ≠ 0}) =
        ⟨majoranaStarPoly a stars z₀.1, majoranaStarPoly_ne_zero_on ha stars z₀.2⟩ := W.2
    exact congrArg Subtype.val (h1.trans h2.symm)
  exact Complex.exp_eq_exp_iff_exists_int.mp h_exp

open Classical in
/-- **Exact exponential monodromy period theorem**: along the circular loop
`circleLoop stars c R` avoiding `stars` (`0 ≤ R`), `Complex.isCoveringMap_exp.monodromy`
of `P ∘ circleLoop` shifts any fiber point `W` by exact period
`2 * π * I * #{m | stars m ∈ ball c R}`. -/
theorem exp_monodromy_majorana_period {r : ℕ} (a : ℂ) (ha : a ≠ 0) (stars : Fin r → ℂ)
    (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (havoid : ∀ m : Fin r, stars m ∉ Metric.sphere c R)
    (W : (fun w : ℂ => (⟨Complex.exp w, Complex.exp_ne_zero w⟩ : {w : ℂ // w ≠ 0})) ⁻¹'
      {⟨majoranaStarPoly a stars (c + R),
        majoranaStarPoly_ne_zero_on ha stars (by
          rw [mem_puncturedPlane_starFinset_iff]
          intro m hm
          have h0 : circleMap c R 0 ∈ Metric.sphere c R := circleMap_mem_sphere c hR 0
          simp only [circleMap, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at h0
          exact havoid m (hm ▸ h0))⟩}) :
    (Complex.isCoveringMap_exp.monodromy
        (Path.Homotopic.Quotient.mk
          (majoranaImageLoop a ha stars
            (circleLoop stars c R (by rwa [abs_of_nonneg hR])))) W : ℂ) =
      (W : ℂ) +
        2 * Real.pi * Complex.I *
          ((Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card : ℂ) := by
  let P := majoranaStarPoly a stars
  let integrand : ℝ → ℂ := fun τ =>
    deriv (circleMap c R) τ * logDeriv P (circleMap c R τ)
  let L : ℝ → ℂ := fun t => ∫ τ in (0 : ℝ)..(2 * Real.pi * t), integrand τ
  have hcont_integrand : Continuous integrand := by
    have hcont_deriv : Continuous (deriv (circleMap c R)) := by
      have hfun : deriv (circleMap c R) = fun τ => circleMap 0 R τ * Complex.I :=
        funext (deriv_circleMap c R)
      rw [hfun]
      exact (continuous_circleMap 0 R).mul continuous_const
    have hcont_log : Continuous (fun τ => logDeriv P (circleMap c R τ)) := by
      have hdiff_log : DifferentiableOn ℂ (logDeriv P) (puncturedPlane (starFinset stars)) :=
        differentiableOn_logDeriv_majoranaStarPoly a ha stars
      refine hdiff_log.continuousOn.comp_continuous (continuous_circleMap c R) fun τ => ?_
      rw [mem_puncturedPlane_starFinset_iff]
      intro m hm
      exact havoid m (hm ▸ circleMap_mem_sphere c hR τ)
    exact hcont_deriv.mul hcont_log
  have hderiv_L : ∀ t : ℝ,
      HasDerivAt L ((2 * Real.pi : ℂ) * integrand (2 * Real.pi * t)) t := by
    intro t
    have hint_t : IntervalIntegrable integrand volume 0 (2 * Real.pi * t) :=
      hcont_integrand.intervalIntegrable 0 (2 * Real.pi * t)
    have hF : HasDerivAt (fun u => ∫ τ in (0 : ℝ)..u, integrand τ)
        (integrand (2 * Real.pi * t)) (2 * Real.pi * t) :=
      intervalIntegral.integral_hasDerivAt_right hint_t
        (hcont_integrand.stronglyMeasurableAtFilter _ _) hcont_integrand.continuousAt
    have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hcomp := hF.scomp t hlin
    simpa [L, Function.comp_def, Complex.real_smul, mul_comm] using hcomp
  have hderiv_P : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => P (circleMap c R (2 * Real.pi * s)))
        ((2 * Real.pi : ℂ) * deriv (circleMap c R) (2 * Real.pi * t) *
          deriv P (circleMap c R (2 * Real.pi * t))) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => circleMap c R (2 * Real.pi * s))
        ((2 * Real.pi : ℂ) * deriv (circleMap c R) (2 * Real.pi * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
      have hc : HasDerivAt (circleMap c R) (deriv (circleMap c R) (2 * Real.pi * t))
          (2 * Real.pi * t) := by
        rw [deriv_circleMap]
        exact hasDerivAt_circleMap c R (2 * Real.pi * t)
      have hcomp := hc.scomp t hlin
      simpa [Function.comp_def, Complex.real_smul, mul_comm] using hcomp
    have h2 : HasDerivAt P (deriv P (circleMap c R (2 * Real.pi * t)))
        (circleMap c R (2 * Real.pi * t)) :=
      (differentiableAt_majoranaStarPoly a stars _).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_assoc] using h2.scomp t h1
  have hderiv_prod_zero : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => P (circleMap c R (2 * Real.pi * s)) * Complex.exp (-L s)) 0 t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ => Complex.exp (-L s))
        (Complex.exp (-L t) * -((2 * Real.pi : ℂ) * integrand (2 * Real.pi * t))) t :=
      (hderiv_L t).neg.cexp
    have hmul := (hderiv_P t).mul hexp
    have hzero_val :
        ((2 * Real.pi : ℂ) * deriv (circleMap c R) (2 * Real.pi * t) *
            deriv P (circleMap c R (2 * Real.pi * t))) * Complex.exp (-L t) +
          P (circleMap c R (2 * Real.pi * t)) *
            (Complex.exp (-L t) * -((2 * Real.pi : ℂ) * integrand (2 * Real.pi * t))) = 0 := by
      have hPne : P (circleMap c R (2 * Real.pi * t)) ≠ 0 := by
        refine majoranaStarPoly_ne_zero ha stars fun m hm => ?_
        exact havoid m (hm ▸ circleMap_mem_sphere c hR (2 * Real.pi * t))
      simp only [integrand, logDeriv_apply]
      field_simp [hPne]
      ring
    convert hmul using 1
    exact hzero_val.symm
  have hconst_prod : ∀ t : ℝ,
      P (circleMap c R (2 * Real.pi * t)) * Complex.exp (-L t) = P (c + R) := by
    intro t
    have h0 := is_const_of_deriv_eq_zero
      (fun s => (hderiv_prod_zero s).differentiableAt)
      (fun s => (hderiv_prod_zero s).deriv) t 0
    have hL0 : L 0 = 0 := by simp [L]
    simpa [circleMap, hL0] using h0
  have hexp_lift : ∀ t : ℝ,
      Complex.exp ((W : ℂ) + L t) = P (circleMap c R (2 * Real.pi * t)) := by
    intro t
    have hW : Complex.exp (W : ℂ) = P (c + R) :=
      congrArg Subtype.val W.2
    rw [Complex.exp_add, hW, ← hconst_prod t, mul_assoc, ← Complex.exp_add, neg_add_cancel,
      Complex.exp_zero, mul_one]
  let Γ : C(unitInterval, ℂ) :=
    ⟨fun t => (W : ℂ) + L (t : ℝ),
      continuous_const.add <|
        (intervalIntegral.continuous_primitive (fun a b => hcont_integrand.intervalIntegrable a b) 0).comp
          (continuous_const.mul continuous_subtype_val)⟩
  have hΓ_lifts : (fun w : ℂ => (⟨Complex.exp w, Complex.exp_ne_zero w⟩ : {w : ℂ // w ≠ 0})) ∘ Γ =
      majoranaImageLoop a ha stars (circleLoop stars c R (by rwa [abs_of_nonneg hR])) := by
    ext1 t
    exact Subtype.ext (hexp_lift (t : ℝ))
  have hΓ_zero : Γ 0 = (W : ℂ) := by
    simp [Γ, L]
  have hmono := Complex.isCoveringMap_exp.monodromy_eq_apply_one hΓ_lifts hΓ_zero
  have hL1 : L 1 = ∮ z in C(c, R), logDeriv P z := by
    simp [L, circleIntegral, integrand, smul_eq_mul]
  calc
    (Complex.isCoveringMap_exp.monodromy
        (Path.Homotopic.Quotient.mk
          (majoranaImageLoop a ha stars
            (circleLoop stars c R (by rwa [abs_of_nonneg hR])))) W : ℂ)
        = Γ 1 := hmono
    _ = (W : ℂ) + L 1 := by simp [Γ]
    _ = (W : ℂ) + 2 * Real.pi * Complex.I *
          ((Finset.univ.filter (fun m : Fin r => stars m ∈ Metric.ball c R)).card : ℂ) := by
        rw [hL1, circleIntegral_logDeriv_majoranaStarPoly a ha stars c hR havoid]

/-- The `ℤ₂` two-sheet monodromy phase factor `exp ((1 / 2) * (2πi ν)) = (-1)^ν`
for the double cover `w² = P(z)` around a cluster of `ν` enclosed Majorana stars. -/
def twoSheetMonodromySign (ν : ℕ) : ℂ :=
  Complex.exp ((1 / 2 : ℂ) * (2 * Real.pi * Complex.I * (ν : ℂ)))

theorem twoSheetMonodromySign_eq_neg_one_pow (ν : ℕ) :
    twoSheetMonodromySign ν = (-1 : ℂ) ^ ν := by
  unfold twoSheetMonodromySign
  have hexp :
      (1 / 2 : ℂ) * (2 * Real.pi * Complex.I * (ν : ℂ)) = (ν : ℂ) * (Real.pi * Complex.I) := by
    ring
  rw [hexp, Complex.exp_nat_mul, Complex.exp_pi_mul_I]

theorem twoSheetMonodromySign_one : twoSheetMonodromySign 1 = -1 := by
  simp [twoSheetMonodromySign_eq_neg_one_pow]

theorem twoSheetMonodromySign_two : twoSheetMonodromySign 2 = 1 := by
  simp [twoSheetMonodromySign_eq_neg_one_pow]

theorem twoSheetMonodromySign_even {ν : ℕ} (hν : Even ν) :
    twoSheetMonodromySign ν = 1 := by
  rw [twoSheetMonodromySign_eq_neg_one_pow]
  exact hν.neg_one_pow

theorem twoSheetMonodromySign_odd {ν : ℕ} (hν : Odd ν) :
    twoSheetMonodromySign ν = -1 := by
  rw [twoSheetMonodromySign_eq_neg_one_pow]
  exact hν.neg_one_pow

/-- Half-angle lift of `w² = P(z)` along `circleLoop`: shifting the log-branch by half
the enclosed period multiplies the square-root sheet `w₀` by `twoSheetMonodromySign ν`. -/
theorem twoSheet_monodromy_sqrt_sheet {w₀ W : ℂ} (hsq : w₀ ^ 2 = Complex.exp W)
    (ν : ℕ) :
    (w₀ * twoSheetMonodromySign ν) ^ 2 = Complex.exp (W + 2 * Real.pi * Complex.I * (ν : ℂ)) := by
  rw [twoSheetMonodromySign_eq_neg_one_pow, mul_pow, ← pow_mul, mul_comm ν 2, pow_mul]
  norm_num
  rw [hsq, Complex.exp_add, mul_comm (2 * Real.pi * Complex.I) (ν : ℂ),
    Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, mul_one]

end ExponentialAndTwoSheetMonodromy

end InfoGeometry.Canonical.PuncturedCelestialDeRhamMonodromy
