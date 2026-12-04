/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.InnerProductSpace.StandardSubspace
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import InfoGeometry.Modular.ConnesCocycle
import InfoGeometry.OperatorAlgebra.ConstructiveConnesCocycle
import InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
import InfoGeometry.OperatorAlgebra.BimoduleCorrespondence
import InfoGeometry.Canonical.RealTomitaStandardSubspace
import InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality

/-!
# Modular Flows, Connes Radon–Nikodym Cocycles, and `StandardSubspace`

Unifies `Modular.ConnesCocycle` and `ConstructiveConnesCocycle`, bridges Mathlib
`StandardSubspace` to `RealTomitaStandardSubspace`, lifts `MeasuredGroupoidCocycle` modular
unitaries to `W*(R, σ)` with diagonal Connes cocycles, constructs exact noncommutative
`M_n(ℂ)` modular flows and Connes cocycles, and records `BUCKET 3` analytic boundaries.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.ModularFlowConnesCocycle

universe u

section CocycleLayerUnification
open InfoGeometry.Modular.ConnesCocycle InfoGeometry.OperatorAlgebra.OperatorThermodynamics
open InfoGeometry.OperatorAlgebra.ConstructiveConnesCocycle
variable {R : Type*} [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A] [StarRing A]

def modularFlowToStarAlgEquiv (σ : ModularFlow R A) (t : ℝ) : A ≃⋆ₐ[R] A where
  toFun := σ t; invFun := σ (-t)
  left_inv x := by rw [← flow_add σ (-t) t x, neg_add_cancel, flow_zero]
  right_inv x := by rw [← flow_add σ t (-t) x, add_neg_cancel, flow_zero]
  map_mul' := map_mul (σ t); map_add' := map_add (σ t); map_smul' := map_smul (σ t); map_star' := map_star (σ t)

def modularFlowToOperatorFlow (σ : ModularFlow R A) : OperatorFlow A where
  flow t := (modularFlowToStarAlgEquiv σ t).toMulEquiv
  flow_zero x := flow_zero σ x; flow_add s t x := flow_add σ s t x

def perturbedModularFlow {σ : ModularFlow R A} (c : ConnesOneCocycle σ) : ModularFlow R A where
  toFun t :=
    { toFun := perturbedFlow c t
      map_one' := by simp [perturbedFlow]
      map_mul' := fun x y => by
        simp only [perturbedFlow, map_mul, mul_assoc]
        calc c.u t * (σ t x * (σ t y * star (c.u t)))
            = c.u t * (σ t x * ((star (c.u t) * c.u t) * (σ t y * star (c.u t)))) := by rw [c.unitary_right t, one_mul]
          _ = _ := by simp only [mul_assoc]
      map_zero' := by simp [perturbedFlow]
      map_add' := fun x y => by simp [perturbedFlow, mul_add, add_mul]
      commutes' := fun r => by simp only [perturbedFlow, Algebra.algebraMap_eq_smul_one, map_smul, map_one, mul_smul_comm, smul_mul_assoc, mul_one, c.unitary_left]
      map_star' := fun x => by simp [perturbedFlow, map_star, star_mul, mul_assoc] }
  map_zero := by ext x; exact perturbedFlow_zero c x
  map_add s t x := perturbedFlow_add c s t x

def connesOneCocycleToData {σ : ModularFlow R A} (c : ConnesOneCocycle σ) :
    ConnesCocycleData A (modularFlowToOperatorFlow (perturbedModularFlow c)) (modularFlowToOperatorFlow σ) := ⟨c.u⟩

theorem connesOneCocycleToData_isConnesCocycle {σ : ModularFlow R A} (c : ConnesOneCocycle σ) :
    IsConnesCocycle (connesOneCocycleToData c) := fun s t => c.cocycle_id s t

theorem connesOneCocycleToData_intertwines {σ : ModularFlow R A} (c : ConnesOneCocycle σ) :
    Intertwines (connesOneCocycleToData c) := by
  intro t x; change perturbedFlow c t x * c.u t = c.u t * σ t x; dsimp only [perturbedFlow]; rw [mul_assoc, mul_assoc, c.unitary_right t, mul_one]

def connesCocycleDataToOneCocycle {σ₁ σ₂ : ModularFlow R A}
    (C : ConnesCocycleData A (modularFlowToOperatorFlow σ₂) (modularFlowToOperatorFlow σ₁))
    (hCoc : IsConnesCocycle C) (hZero : C.u 0 = 1) (hUnitL : ∀ t : ℝ, C.u t * star (C.u t) = 1)
    (hUnitR : ∀ t : ℝ, star (C.u t) * C.u t = 1) : ConnesOneCocycle σ₁ := ⟨C.u, hCoc, hZero, hUnitL, hUnitR⟩

theorem perturbedFlow_connesCocycleDataToOneCocycle {σ₁ σ₂ : ModularFlow R A}
    (C : ConnesCocycleData A (modularFlowToOperatorFlow σ₂) (modularFlowToOperatorFlow σ₁))
    (hCoc : IsConnesCocycle C) (hInt : Intertwines C) (hZero : C.u 0 = 1)
    (hUnitL : ∀ t : ℝ, C.u t * star (C.u t) = 1) (hUnitR : ∀ t : ℝ, star (C.u t) * C.u t = 1) (t : ℝ) (x : A) :
    perturbedFlow (connesCocycleDataToOneCocycle C hCoc hZero hUnitL hUnitR) t x = σ₂ t x := by
  have h := hInt t x; change σ₂ t x * C.u t = C.u t * σ₁ t x at h
  change C.u t * σ₁ t x * star (C.u t) = σ₂ t x; rw [← h, mul_assoc, hUnitL t, mul_one]

def chainConnesOneCocycle {σ₁ σ₂ : ModularFlow R A} (c₁₂ : ConnesOneCocycle σ₂)
    (c₂₁ : ConnesOneCocycle σ₁) (hFlow : ∀ t x, perturbedFlow c₂₁ t x = σ₂ t x) : ConnesOneCocycle σ₁ :=
  let d₁₂ : ConnesCocycleData A (modularFlowToOperatorFlow (perturbedModularFlow c₁₂)) (modularFlowToOperatorFlow (perturbedModularFlow c₂₁)) := ⟨c₁₂.u⟩
  let d₂₁ := connesOneCocycleToData c₂₁
  ⟨(chain_cocycles d₁₂ d₂₁).u,
    chain_cocycles_isConnesCocycle d₁₂ d₂₁ (fun s t => by have hc := c₁₂.cocycle_id s t; change c₁₂.u (s + t) = c₁₂.u s * perturbedFlow c₂₁ s (c₁₂.u t); rw [hc, hFlow])
      (connesOneCocycleToData_isConnesCocycle c₂₁) (connesOneCocycleToData_intertwines c₂₁),
    by simp [chain_cocycles, d₁₂, d₂₁, connesOneCocycleToData],
    fun t => by simp only [chain_cocycles, d₁₂, d₂₁, connesOneCocycleToData, star_mul]; rw [mul_assoc (c₁₂.u t), ← mul_assoc (c₂₁.u t), c₂₁.unitary_left t, one_mul, c₁₂.unitary_left t],
    fun t => by simp only [chain_cocycles, d₁₂, d₂₁, connesOneCocycleToData, star_mul]; rw [mul_assoc (star (c₂₁.u t)), ← mul_assoc (star (c₁₂.u t)), c₁₂.unitary_right t, one_mul, c₂₁.unitary_right t]⟩

theorem cocycle_prod_law_eq_chain (σ : ModularFlow R A) (u₁ u₂ : ℝ → A)
    (h₁ : ∀ s t, u₁ (s + t) = u₁ s * σ s (u₁ t)) (h₂ : ∀ s t, u₂ (s + t) = u₂ s * σ s (u₂ t))
    (h_comm : ∀ s t, σ s (u₁ t) * u₂ s = u₂ s * σ s (u₁ t)) (s t : ℝ) :
    (chain_cocycles (⟨u₁⟩ : ConnesCocycleData A (modularFlowToOperatorFlow σ) (modularFlowToOperatorFlow σ))
      (⟨u₂⟩ : ConnesCocycleData A (modularFlowToOperatorFlow σ) (modularFlowToOperatorFlow σ))).u (s + t) =
      (u₁ s * u₂ s) * σ s (u₁ t * u₂ t) := cocycle_prod_law (σ := σ) u₁ u₂ h₁ h₂ h_comm s t
end CocycleLayerUnification

section StandardSubspaceBridge
open ClosedSubmodule
open scoped ComplexInnerProductSpace
open InfoGeometry.Canonical.RealTomitaStandardSubspace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem closedSubmodule_mulI_toSubmodule (K : ClosedSubmodule ℝ H) :
    K.mulI.toSubmodule = ImaginarySubmodule (H := H) K.toSubmodule := by
  rw [ClosedSubmodule.mapEquiv_apply, ImaginarySubmodule]; congr 1

theorem closedSubmodule_isStandard_iff (K : ClosedSubmodule ℝ H) :
    IsStandardSubspace (H := H) K.toSubmodule ↔ (K ⊓ K.mulI = ⊥ ∧ K ⊔ K.mulI = ⊤) := by
  have hSep : K.toSubmodule ⊓ ImaginarySubmodule (H := H) K.toSubmodule = ⊥ ↔ K ⊓ K.mulI = ⊥ := by
    rw [← closedSubmodule_mulI_toSubmodule, ← ClosedSubmodule.toSubmodule_inf, ← ClosedSubmodule.toSubmodule_bot, ClosedSubmodule.toSubmodule_injective.eq_iff]
  have hCyc : Dense ((↑(K.toSubmodule ⊔ ImaginarySubmodule (H := H) K.toSubmodule) : Set H)) ↔ K ⊔ K.mulI = ⊤ := by
    rw [← closedSubmodule_mulI_toSubmodule, dense_iff_closure_eq]
    have hsup : (↑(K ⊔ K.mulI) : Set H) = closure (↑(K.toSubmodule ⊔ K.mulI.toSubmodule) : Set H) := ClosedSubmodule.coe_sup (R := ℝ) (N := H) (s := K) (t := K.mulI)
    have htop : ((⊤ : ClosedSubmodule ℝ H) : Set H) = Set.univ := rfl
    rw [← hsup, ← htop, SetLike.coe_set_eq]
  simpa [IsStandardSubspace, and_comm] using and_congr hCyc hSep

theorem standardSubspace_isStandardSubspace (S : StandardSubspace H) :
    IsStandardSubspace (H := H) S.toClosedSubmodule.toSubmodule := (closedSubmodule_isStandard_iff S.toClosedSubmodule).mpr ⟨S.IsSeparating, S.IsCyclic⟩

def toStandardSubspace (K : Submodule ℝ H) (hClosed : IsClosed (K : Set H))
    (hK : IsStandardSubspace (H := H) K) : StandardSubspace H :=
  let Kc : ClosedSubmodule ℝ H := ⟨K, hClosed⟩; let hP := (closedSubmodule_isStandard_iff Kc).mp hK; ⟨Kc, hP.1, hP.2⟩

theorem toStandardSubspace_toSubmodule (K : Submodule ℝ H) (hClosed : IsClosed (K : Set H))
    (hK : IsStandardSubspace (H := H) K) : (toStandardSubspace K hClosed hK).toClosedSubmodule.toSubmodule = K := rfl
theorem toStandardSubspace_roundtrip (S : StandardSubspace H) :
    toStandardSubspace S.toClosedSubmodule.toSubmodule S.toClosedSubmodule.isClosed (standardSubspace_isStandardSubspace S) = S := by ext x; rfl
theorem symplComp_isStandardSubspace [CompleteSpace H] (S : StandardSubspace H) :
    IsStandardSubspace (H := H) S.symplComp.toClosedSubmodule.toSubmodule := standardSubspace_isStandardSubspace S.symplComp
theorem symplComp_symplComp_duality [CompleteSpace H] (S : StandardSubspace H) : S.symplComp.symplComp = S := StandardSubspace.symplComp_symplComp_eq S
theorem mem_symplComp_toSubmodule_iff [CompleteSpace H] (S : StandardSubspace H) (x : H) :
    x ∈ S.symplComp.toClosedSubmodule.toSubmodule ↔ ∀ y ∈ S.toClosedSubmodule.toSubmodule, (inner ℂ y x).im = 0 := ClosedSubmodule.mem_symplComp_iff
end StandardSubspaceBridge

section GroupoidModularFlow
open scoped ComplexInnerProductSpace
open InfoGeometry.Modular.ConnesCocycle InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
open InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier
variable (R : CountableMeasuredEquivRelation.{u}) [Countable R.X] [MeasurableSingletonClass R.X]

private lemma modularUnitaryOp_toCLM_zero (D : RadonNikodymOneCocycle R) : (modularUnitaryOp R D 0).toContinuousLinearMap = 1 := by ext1 ξ; exact modularUnitaryOp_zero R D ξ
private lemma modularUnitaryOp_toCLM_add (D : RadonNikodymOneCocycle R) (s t : ℝ) :
    (modularUnitaryOp R D (s + t)).toContinuousLinearMap = (modularUnitaryOp R D s).toContinuousLinearMap * (modularUnitaryOp R D t).toContinuousLinearMap := by
  ext1 ξ; exact modularUnitaryOp_add R D s t ξ
private lemma modularUnitaryOp_toCLM_star (D : RadonNikodymOneCocycle R) (t : ℝ) :
    star (modularUnitaryOp R D t).toContinuousLinearMap = (modularUnitaryOp R D (-t)).toContinuousLinearMap := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro η ξ
  have h1 := (modularUnitaryOp R D t).inner_map_map (modularUnitaryOp R D (-t) η) ξ
  rw [← modularUnitaryOp_add, add_neg_cancel, modularUnitaryOp_zero] at h1
  change ⟪(modularUnitaryOp R D (-t)) η, ξ⟫ = ⟪η, (modularUnitaryOp R D t) ξ⟫; exact h1.symm
private lemma modularUnitaryOp_apply_ae (D : RadonNikodymOneCocycle R) (t : ℝ) (ξ : L2R R) :
    (modularUnitaryOp R D t ξ : RelPair R.rel → ℂ) =ᵐ[R.νR] modularUnitaryFun R D t ξ := by
  have _ : Countable (RelPair R.rel) := Subtype.countable
  refine (MeasureTheory.MemLp.mono' (MeasureTheory.Lp.memLp ξ).norm
    (measurable_of_countable (modularUnitaryFun R D t ξ)).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)).coeFn_toLp
  have hre : Complex.exp (Complex.I * (t : ℂ) * (Real.log (D.toFun p) : ℂ)) = Complex.exp (((t * Real.log (D.toFun p) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  simp only [modularUnitaryFun, norm_mul, hre, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]

def groupoidModularUnitary (D : RadonNikodymOneCocycle R) (t : ℝ) : unitary (L2R R →L[ℂ] L2R R) :=
  ⟨(modularUnitaryOp R D t).toContinuousLinearMap, by
    rw [Unitary.mem_iff, modularUnitaryOp_toCLM_star, ← modularUnitaryOp_toCLM_add, ← modularUnitaryOp_toCLM_add, neg_add_cancel, add_neg_cancel, modularUnitaryOp_toCLM_zero]; exact ⟨rfl, rfl⟩⟩

def groupoidModularFlow (D : RadonNikodymOneCocycle R) : ModularFlow ℂ (L2R R →L[ℂ] L2R R) where
  toFun t := (Unitary.conjStarAlgAut ℂ (L2R R →L[ℂ] L2R R) (groupoidModularUnitary R D t)).toStarAlgHom
  map_zero := by
    ext1 T; change (groupoidModularUnitary R D 0 : L2R R →L[ℂ] L2R R) * T * star (groupoidModularUnitary R D 0 : L2R R →L[ℂ] L2R R) = T
    have h0 : (groupoidModularUnitary R D 0 : L2R R →L[ℂ] L2R R) = 1 := modularUnitaryOp_toCLM_zero R D; rw [h0, star_one, one_mul, mul_one]
  map_add s t T := by
    have hadd : groupoidModularUnitary R D (s + t) = groupoidModularUnitary R D s * groupoidModularUnitary R D t := by ext1; exact modularUnitaryOp_toCLM_add R D s t
    change (Unitary.conjStarAlgAut ℂ (L2R R →L[ℂ] L2R R) (groupoidModularUnitary R D (s + t))) T =
      (Unitary.conjStarAlgAut ℂ (L2R R →L[ℂ] L2R R) (groupoidModularUnitary R D s)) ((Unitary.conjStarAlgAut ℂ (L2R R →L[ℂ] L2R R) (groupoidModularUnitary R D t)) T)
    rw [hadd, Unitary.conjStarAlgAut_mul_apply]

theorem groupoidModularFlow_apply (D : RadonNikodymOneCocycle R) (t : ℝ) (T : L2R R →L[ℂ] L2R R) :
    groupoidModularFlow R D t T = (modularUnitaryOp R D t).toContinuousLinearMap * T * (modularUnitaryOp R D (-t)).toContinuousLinearMap := by
  change (modularUnitaryOp R D t).toContinuousLinearMap * T * star (modularUnitaryOp R D t).toContinuousLinearMap = _; rw [modularUnitaryOp_toCLM_star]

theorem groupoidModularFlow_diagMulOp (D : RadonNikodymOneCocycle R) (t : ℝ) (f : Linftyc R.X R.μ) :
    groupoidModularFlow R D t (diagMulOp R f) = diagMulOp R f := by
  rw [groupoidModularFlow_apply, modularUnitaryOp_comm_diagMulOp, mul_assoc, ← modularUnitaryOp_toCLM_add, add_neg_cancel, modularUnitaryOp_toCLM_zero, mul_one]

/-- `groupoidModularFlow R D` acts trivially on EVERY `T ∈ diagonalCartanSubalgebra R`. -/
theorem groupoidModularFlow_eq_self_of_mem_diagonalCartan (D : RadonNikodymOneCocycle R) (t : ℝ)
    {T : L2R R →L[ℂ] L2R R} (hT : T ∈ diagonalCartanSubalgebra R) : groupoidModularFlow R D t T = T := by
  have hU : (modularUnitaryOp R D t).toContinuousLinearMap ∈ (StarSubalgebra.centralizer ℂ (Set.range (diagMulOp R)) : Set (L2R R →L[ℂ] L2R R)) := by
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]; rintro _ ⟨f, rfl⟩
    refine ⟨(modularUnitaryOp_comm_diagMulOp R D t f).symm, ?_⟩; rw [diagMulOp_star]; exact (modularUnitaryOp_comm_diagMulOp R D t (star f)).symm
  have hT' : T ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range (diagMulOp R)) : Set (L2R R →L[ℂ] L2R R)) := hT
  rw [StarSubalgebra.mem_centralizer_iff] at hT'
  rw [groupoidModularFlow_apply, (hT' _ hU).1, mul_assoc, ← modularUnitaryOp_toCLM_add, add_neg_cancel, modularUnitaryOp_toCLM_zero, mul_one]

def diagWeightPhaseLinfty (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (t : ℝ) : Linftyc R.X R.μ :=
  linftyOfBound R (fun x => Complex.exp (Complex.I * (t : ℂ) * (Real.log (w₂ x / w₁ x) : ℂ))) 1 fun x => by
    have hre : Complex.exp (Complex.I * (t : ℂ) * (Real.log (w₂ x / w₁ x) : ℂ)) = Complex.exp (((t * Real.log (w₂ x / w₁ x) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
    have _ := hw₁ x; have _ := hw₂ x; rw [hre, Complex.norm_exp_ofReal_mul_I]

omit [Countable R.X] [MeasurableSingletonClass R.X] in
theorem diagWeightPhase_eq_cpow {w₁ w₂ : R.X → ℝ} (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (t : ℝ) (x : R.X) :
    Complex.exp (Complex.I * (t : ℂ) * (Real.log (w₂ x / w₁ x) : ℂ)) = ((w₂ x / w₁ x : ℝ) : ℂ) ^ (Complex.I * (t : ℂ)) := by
  have hr := div_pos (hw₂ x) (hw₁ x); rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'), ← Complex.ofReal_log hr.le]; congr 1; ring

def diagConnesCocycleOp (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (t : ℝ) : L2R R →L[ℂ] L2R R :=
  diagMulOp R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t)

theorem diagConnesCocycleOp_mem_diagonalCartan (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (t : ℝ) :
    diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t ∈ diagonalCartanSubalgebra R := diagMulOp_mem_diagonalCartan R _

omit [Countable R.X] [MeasurableSingletonClass R.X] in
private lemma diagMulOp_mul_eq_of_ae (f₁ f₂ g : Linftyc R.X R.μ) (h : ∀ᵐ x ∂ R.μ, (f₁ : R.X → ℂ) x * (f₂ : R.X → ℂ) x = (g : R.X → ℂ) x) :
    diagMulOp R f₁ * diagMulOp R f₂ = diagMulOp R g := by
  ext1 ξ; apply MeasureTheory.Lp.ext
  filter_upwards [diagMulOp_apply_ae R f₁ (diagMulOp R f₂ ξ), diagMulOp_apply_ae R f₂ ξ, diagMulOp_apply_ae R g ξ, (fstQuasiMeasurePreserving R).tendsto_ae.eventually h] with p h1 h2 hg hm
  change (diagMulOp R f₁ (diagMulOp R f₂ ξ) : RelPair R.rel → ℂ) p = (diagMulOp R g ξ : RelPair R.rel → ℂ) p; rw [h1, h2, hg, ← mul_assoc, hm]

private lemma diagConnesCocycleOp_star (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (t : ℝ) :
    star (diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t) = diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ (-t) := by
  rw [diagConnesCocycleOp, diagMulOp_star]; ext1 ξ; apply MeasureTheory.Lp.ext
  filter_upwards [diagMulOp_apply_ae R (star (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t)) ξ, diagMulOp_apply_ae R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ (-t)) ξ,
    (fstQuasiMeasurePreserving R).tendsto_ae.eventually (MeasureTheory.Lp.coeFn_star (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t)),
    (fstQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _), (fstQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _)] with p h1 h2 h3 h4 h5
  change (diagMulOp R _ ξ : RelPair R.rel → ℂ) p = (diagMulOp R _ ξ : RelPair R.rel → ℂ) p
  change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) p.1.1 = _ at h4; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ (-t) : R.X → ℂ) p.1.1 = _ at h5
  rw [h1, h2, h3, Pi.star_apply, h4, h5, Complex.star_def, ← Complex.exp_conj]; congr 2; simp [Complex.conj_ofReal, Complex.conj_I]

def diagConnesCocycle (D₁ : RadonNikodymOneCocycle R) (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) :
    ConnesOneCocycle (groupoidModularFlow R D₁) :=
  have hzero : diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ 0 = 1 := by
    ext1 ξ; apply MeasureTheory.Lp.ext
    filter_upwards [diagMulOp_apply_ae R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ 0) ξ, (fstQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _)] with p h1 h2
    change (diagMulOp R _ ξ : RelPair R.rel → ℂ) p = (ξ : RelPair R.rel → ℂ) p; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ 0 : R.X → ℂ) p.1.1 = _ at h2; rw [h1, h2]; simp
  have hadd : ∀ s t, diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ (s + t) = diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ s * diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t := fun s t => by
    refine (diagMulOp_mul_eq_of_ae R _ _ _ ?_).symm
    filter_upwards [linftyOfBound_ae R _ 1 _, linftyOfBound_ae R _ 1 _, linftyOfBound_ae R _ 1 _] with x hs ht hst
    change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ s : R.X → ℂ) x = _ at hs; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) x = _ at ht
    change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ (s + t) : R.X → ℂ) x = _ at hst; rw [hs, ht, hst, ← Complex.exp_add]; congr 1; push_cast; ring
  ⟨diagConnesCocycleOp R w₁ w₂ hw₁ hw₂, fun s t => by rw [hadd]; dsimp only [diagConnesCocycleOp]; rw [groupoidModularFlow_diagMulOp],
    hzero, fun t => by rw [diagConnesCocycleOp_star, ← hadd, add_neg_cancel, hzero], fun t => by rw [diagConnesCocycleOp_star, ← hadd, neg_add_cancel, hzero]⟩

theorem rightDiagMulOp_comm_of_mem_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R)
    {T : L2R R →L[ℂ] L2R R} (hT : T ∈ feldmanMooreVonNeumannAlgebra R σ) (g : Linftyc R.X R.μ) : T * rightDiagMulOp R g = rightDiagMulOp R g * T := by
  have hz : rightDiagMulOp R g ∈ (StarSubalgebra.centralizer ℂ (Set.range (leftRegularRep R σ)) : Set (L2R R →L[ℂ] L2R R)) := by
    rw [SetLike.mem_coe, StarSubalgebra.mem_centralizer_iff]; rintro _ ⟨a, rfl⟩
    refine ⟨leftRegularOp_comm_rightDiagMulOp R σ a.kernel g, ?_⟩
    change star (leftRegularRep R σ a) * rightDiagMulOp R g = rightDiagMulOp R g * star (leftRegularRep R σ a)
    rw [← map_star]; exact leftRegularOp_comm_rightDiagMulOp R σ (star a).kernel g
  have hT' : T ∈ StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (Set.range (leftRegularRep R σ)) : Set (L2R R →L[ℂ] L2R R)) := hT
  rw [StarSubalgebra.mem_centralizer_iff] at hT'; exact (hT' _ hz).1.symm

private lemma diag_modular_intertwine_left (D₁ D₂ : RadonNikodymOneCocycle R) (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x)
    (hD : ∀ p : RelPair R.rel, D₂.toFun p = (w₂ p.1.1 / w₁ p.1.1) / (w₂ p.1.2 / w₁ p.1.2) * D₁.toFun p) (t : ℝ) :
    diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t * (modularUnitaryOp R D₁ t).toContinuousLinearMap =
      (modularUnitaryOp R D₂ t).toContinuousLinearMap * rightDiagMulOp R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t) := by
  ext1 ξ; apply MeasureTheory.Lp.ext
  filter_upwards [diagMulOp_apply_ae R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t) (modularUnitaryOp R D₁ t ξ), modularUnitaryOp_apply_ae R D₁ t ξ,
    modularUnitaryOp_apply_ae R D₂ t (rightDiagMulOp R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t) ξ), rightDiagMulOp_apply_ae R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t) ξ,
    (fstQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _), (sndQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _)] with p hL1 hL2 hR1 hR2 hfp hsp
  change (diagMulOp R _ (modularUnitaryOp R D₁ t ξ) : RelPair R.rel → ℂ) p = (modularUnitaryOp R D₂ t (rightDiagMulOp R _ ξ) : RelPair R.rel → ℂ) p
  change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) p.1.1 = _ at hfp; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) p.1.2 = _ at hsp
  rw [hL1, hL2, hR1]; dsimp only [modularUnitaryFun]; rw [hR2, hfp, hsp, hD p]
  have hr1 := div_pos (hw₂ p.1.1) (hw₁ p.1.1); have hr2 := div_pos (hw₂ p.1.2) (hw₁ p.1.2)
  rw [Real.log_mul (div_pos hr1 hr2).ne' (D₁.pos p).ne', Real.log_div hr1.ne' hr2.ne', ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- On `M = feldmanMooreVonNeumannAlgebra R σ`, perturbing `groupoidModularFlow R D₁` yields `D₂`. -/
theorem perturbedFlow_diagConnesCocycle_eq_on_feldmanMoore (σ : NormalizedGroupoidTwoCocycle R) (D₁ D₂ : RadonNikodymOneCocycle R)
    (w₁ w₂ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x)
    (hD : ∀ p : RelPair R.rel, D₂.toFun p = (w₂ p.1.1 / w₁ p.1.1) / (w₂ p.1.2 / w₁ p.1.2) * D₁.toFun p)
    {T : L2R R →L[ℂ] L2R R} (hT : T ∈ feldmanMooreVonNeumannAlgebra R σ) (t : ℝ) :
    perturbedFlow (diagConnesCocycle R D₁ w₁ w₂ hw₁ hw₂) t T = groupoidModularFlow R D₂ t T := by
  have hR_comm : ∀ (t' : ℝ) (g : Linftyc R.X R.μ), (modularUnitaryOp R D₂ t').toContinuousLinearMap * rightDiagMulOp R g = rightDiagMulOp R g * (modularUnitaryOp R D₂ t').toContinuousLinearMap := fun t' g => by
    ext1 ξ; apply MeasureTheory.Lp.ext
    filter_upwards [modularUnitaryOp_apply_ae R D₂ t' (rightDiagMulOp R g ξ), rightDiagMulOp_apply_ae R g ξ, rightDiagMulOp_apply_ae R g (modularUnitaryOp R D₂ t' ξ), modularUnitaryOp_apply_ae R D₂ t' ξ] with p h1 h2 h3 h4
    change (modularUnitaryOp R D₂ t' (rightDiagMulOp R g ξ) : RelPair R.rel → ℂ) p = (rightDiagMulOp R g (modularUnitaryOp R D₂ t' ξ) : RelPair R.rel → ℂ) p
    rw [h1, h3, h4]; dsimp only [modularUnitaryFun]; rw [h2]; ring
  have hR_id : rightDiagMulOp R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t) * rightDiagMulOp R (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ (-t)) = 1 := by
    ext1 ξ; apply MeasureTheory.Lp.ext
    filter_upwards [rightDiagMulOp_apply_ae R _ (rightDiagMulOp R _ ξ), rightDiagMulOp_apply_ae R _ ξ,
      (sndQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _), (sndQuasiMeasurePreserving R).tendsto_ae.eventually (linftyOfBound_ae R _ 1 _)] with p h1 h2 hs ht
    change (rightDiagMulOp R _ (rightDiagMulOp R _ ξ) : RelPair R.rel → ℂ) p = (ξ : RelPair R.rel → ℂ) p
    change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) p.1.2 = _ at hs; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ (-t) : R.X → ℂ) p.1.2 = _ at ht
    rw [h1, h2, hs, ht, ← mul_assoc, ← Complex.exp_add]; simp
  dsimp only [perturbedFlow, diagConnesCocycle]; rw [groupoidModularFlow_apply, groupoidModularFlow_apply, diagConnesCocycleOp_star]
  have hC1 : (modularUnitaryOp R D₁ (-t)).toContinuousLinearMap * diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ (-t) =
      diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ (-t) * (modularUnitaryOp R D₁ (-t)).toContinuousLinearMap :=
    modularUnitaryOp_comm_diagMulOp R D₁ (-t) _
  simp only [mul_assoc]; rw [hC1, diag_modular_intertwine_left R D₁ D₂ w₁ w₂ hw₁ hw₂ hD (-t), hR_comm (-t)]
  rw [← mul_assoc (diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t), diag_modular_intertwine_left R D₁ D₂ w₁ w₂ hw₁ hw₂ hD t]
  simp only [mul_assoc]; rw [← mul_assoc T (rightDiagMulOp R _), rightDiagMulOp_comm_of_mem_feldmanMoore R σ hT]
  rw [← mul_assoc (rightDiagMulOp R _), ← mul_assoc (rightDiagMulOp R _), hR_id, one_mul]

theorem weightedRNDeriv_ratio_eq (X : Type u) [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (w₁ w₂ : X → NNReal) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x)
    (rel : X → X → Prop) (heq : Equivalence rel) (hmeas : MeasurableSet {p : X × X | rel p.1 p.2}) (p : RelPair rel) :
    (weightedRNDeriv X w₂ hw₂ rel heq hmeas).toFun p = ((w₂ p.1.1 : ℝ) / (w₁ p.1.1 : ℝ)) / ((w₂ p.1.2 : ℝ) / (w₁ p.1.2 : ℝ)) * (weightedRNDeriv X w₁ hw₁ rel heq hmeas).toFun p := by
  change (w₂ p.1.1 : ℝ) / (w₂ p.1.2 : ℝ) = ((w₂ p.1.1 : ℝ) / (w₁ p.1.1 : ℝ)) / ((w₂ p.1.2 : ℝ) / (w₁ p.1.2 : ℝ)) * ((w₁ p.1.1 : ℝ) / (w₁ p.1.2 : ℝ))
  have h1 := (NNReal.coe_pos.mpr (hw₁ p.1.1)).ne'; have h2 := (NNReal.coe_pos.mpr (hw₁ p.1.2)).ne'; have h3 := (NNReal.coe_pos.mpr (hw₂ p.1.2)).ne'; field_simp [h1, h2, h3]

theorem diagConnesCocycleOp_chain (w₁ w₂ w₃ : R.X → ℝ) (hw₁ : ∀ x, 0 < w₁ x) (hw₂ : ∀ x, 0 < w₂ x) (hw₃ : ∀ x, 0 < w₃ x) (t : ℝ) :
    diagConnesCocycleOp R w₂ w₃ hw₂ hw₃ t * diagConnesCocycleOp R w₁ w₂ hw₁ hw₂ t = diagConnesCocycleOp R w₁ w₃ hw₁ hw₃ t := by
  refine diagMulOp_mul_eq_of_ae R _ _ _ ?_
  filter_upwards [linftyOfBound_ae R _ 1 _, linftyOfBound_ae R _ 1 _, linftyOfBound_ae R _ 1 _] with x h23 h12 h13
  change (diagWeightPhaseLinfty R w₂ w₃ hw₂ hw₃ t : R.X → ℂ) x = _ at h23; change (diagWeightPhaseLinfty R w₁ w₂ hw₁ hw₂ t : R.X → ℂ) x = _ at h12
  change (diagWeightPhaseLinfty R w₁ w₃ hw₁ hw₃ t : R.X → ℂ) x = _ at h13; rw [h23, h12, h13, ← Complex.exp_add]
  have hr23 := div_pos (hw₃ x) (hw₂ x); have hr12 := div_pos (hw₂ x) (hw₁ x)
  have hmul : (w₃ x / w₂ x) * (w₂ x / w₁ x) = w₃ x / w₁ x := by have hne := (hw₂ x).ne'; field_simp [hne]
  congr 2; rw [← hmul, Real.log_mul hr23.ne' hr12.ne']; push_cast; ring

theorem twoPoint_diagConnesCocycle_witness (t : ℝ) :
    let w₁ : Fin 2 → ℝ := ![1, 2]; let w₂ : Fin 2 → ℝ := ![1, 1]; let w₃ : Fin 2 → ℝ := ![3, 5]
    let hw₁ : ∀ x, 0 < w₁ x := Fin.forall_fin_two.mpr ⟨by simp [w₁], by simp [w₁]⟩
    let hw₂ : ∀ x, 0 < w₂ x := Fin.forall_fin_two.mpr ⟨by simp [w₂], by simp [w₂]⟩
    let hw₃ : ∀ x, 0 < w₃ x := Fin.forall_fin_two.mpr ⟨by simp [w₃], by simp [w₃]⟩
    letI : Countable twoPointNonUnimodularRelation.X := inferInstanceAs (Countable (Fin 2))
    letI : MeasurableSingletonClass twoPointNonUnimodularRelation.X := @MeasurableSingletonClass.mk (Fin 2) ⊤ fun _ => trivial
    diagConnesCocycleOp twoPointNonUnimodularRelation w₂ w₃ hw₂ hw₃ t * diagConnesCocycleOp twoPointNonUnimodularRelation w₁ w₂ hw₁ hw₂ t =
      diagConnesCocycleOp twoPointNonUnimodularRelation w₁ w₃ hw₁ hw₃ t := by
  intro w₁ w₂ w₃ hw₁ hw₂ hw₃
  exact @diagConnesCocycleOp_chain twoPointNonUnimodularRelation (inferInstanceAs (Countable (Fin 2)))
    (@MeasurableSingletonClass.mk (Fin 2) ⊤ fun _ => trivial) w₁ w₂ w₃ hw₁ hw₂ hw₃ t
end GroupoidModularFlow

section MatrixModularCocycle
open scoped Matrix
open InfoGeometry.Modular.ConnesCocycle InfoGeometry.OperatorAlgebra.ConstructiveConnesCocycle
open InfoGeometry.Canonical.ComplexMatrixTomitaCommutantDuality InfoGeometry.OperatorAlgebra.BimoduleCorrespondence

def expDensityFactor {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) : PositiveComplexDensityFactor n where
  r := NormedSpace.exp ((1 / 2 : ℂ) • H); rInv := NormedSpace.exp ((-(1 / 2 : ℂ)) • H)
  r_herm := by rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp
  rInv_herm := by rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp
  r_mul_rInv := by
    have hc : Commute ((1 / 2 : ℂ) • H) ((-(1 / 2 : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rInv_mul_r := by
    have hc : Commute ((-(1 / 2 : ℂ)) • H) ((1 / 2 : ℂ) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
theorem expDensityFactor_rho {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) : (expDensityFactor H hH).rho = NormedSpace.exp H := by
  change NormedSpace.exp ((1 / 2 : ℂ) • H) * NormedSpace.exp ((1 / 2 : ℂ) • H) = NormedSpace.exp H
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
theorem modularOpC_expDensityFactor {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (X : HSMat n) :
    modularOpC (expDensityFactor H hH) X = NormedSpace.exp H * X * NormedSpace.exp (-H) := by
  unfold modularOpC; rw [expDensityFactor_rho H hH]; congr 1
  change NormedSpace.exp ((-(1 / 2 : ℂ)) • H) * NormedSpace.exp ((-(1 / 2 : ℂ)) • H) = NormedSpace.exp (-H)
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
theorem expDensityFactor_kms_identity {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (A B : HSMat n) :
    (NormedSpace.exp H * (A * (NormedSpace.exp H * B * NormedSpace.exp (-H)))).trace = (NormedSpace.exp H * (B * A)).trace := by
  simpa [expDensityFactor_rho, modularOpC_expDensityFactor] using modularOpC_kms_identity (expDensityFactor H hH) A B

def matrixModUnitary {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) : unitary (HSMat n) :=
  ⟨NormedSpace.exp ((Complex.I * (t : ℂ)) • H), by
    have hstar : star (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) = NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
      change (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ = _
      rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [star_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm]
    have hc : Commute ((-(Complex.I * (t : ℂ))) • H) ((Complex.I * (t : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
    rw [Unitary.mem_iff, hstar, ← Matrix.exp_add_of_commute _ _ hc, ← Matrix.exp_add_of_commute _ _ hc.symm,
      ← add_smul, ← add_smul, neg_add_cancel, add_neg_cancel, zero_smul, NormedSpace.exp_zero]; exact ⟨rfl, rfl⟩⟩
private lemma matrixModUnitary_add {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (s t : ℝ) :
    matrixModUnitary H hH (s + t) = matrixModUnitary H hH s * matrixModUnitary H hH t := by
  ext i j; change (NormedSpace.exp ((Complex.I * ((s + t : ℝ) : ℂ)) • H)) i j = (NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) i j
  have hc : Commute ((Complex.I * (s : ℂ)) • H) ((Complex.I * (t : ℂ)) • H) := ((Commute.refl H).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hc, ← add_smul]; simp [mul_add]
private lemma matrixModUnitary_coe_star {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    star (matrixModUnitary H hH t : HSMat n) = (matrixModUnitary H hH (-t) : HSMat n) := by
  ext i j; change (NormedSpace.exp ((Complex.I * (t : ℂ)) • H))ᴴ i j = (NormedSpace.exp ((Complex.I * ((-t : ℝ) : ℂ)) • H)) i j
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]; simp [star_mul, Complex.conj_I, Complex.conj_ofReal, mul_comm]
private lemma matrixModUnitary_coe_neg_mul {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) :
    (matrixModUnitary H hH (-t) : HSMat n) * (matrixModUnitary H hH t : HSMat n) = 1 := by
  change ((matrixModUnitary H hH (-t) * matrixModUnitary H hH t : unitary (HSMat n)) : HSMat n) = 1
  rw [← matrixModUnitary_add, neg_add_cancel]; ext i j; simp [matrixModUnitary]

def matrixModularFlow {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) : ModularFlow ℂ (HSMat n) where
  toFun t := (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH t)).toStarAlgHom
  map_zero := by ext1 X; simp [matrixModUnitary]
  map_add s t X := by
    change (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH (s + t))) X =
      (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH s)) ((Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H hH t)) X)
    rw [matrixModUnitary_add, Unitary.conjStarAlgAut_mul_apply]
theorem matrixModularFlow_apply {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) (X : HSMat n) :
    matrixModularFlow H hH t X = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * X * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) := by
  change (matrixModUnitary H hH t : HSMat n) * X * star (matrixModUnitary H hH t : HSMat n) = _; rw [matrixModUnitary_coe_star]; simp [matrixModUnitary]
theorem matrixModularFlow_matLeftCLM_conj {n : ℕ} (H : HSMat n) (hH : H.IsHermitian) (t : ℝ) (X : HSMat n) :
    matLeftCLM n (matrixModularFlow H hH t X) = matLeftCLM n (matrixModUnitary H hH t : HSMat n) * matLeftCLM n X * star (matLeftCLM n (matrixModUnitary H hH t : HSMat n)) := by
  rw [matLeftCLM_star]; refine ContinuousLinearMap.ext fun v => ?_
  change hsOfMat (((matrixModUnitary H hH t : HSMat n) * X * star (matrixModUnitary H hH t : HSMat n)) * matOfHS v) =
    matLeftCLM n (matrixModUnitary H hH t : HSMat n) (matLeftCLM n X (matLeftCLM n (matrixModUnitary H hH t : HSMat n)ᴴ v))
  simp only [matLeftCLM_apply, matOfHS_hsOfMat, Matrix.mul_assoc]; rfl

def matrixConnesCocycle {n : ℕ} (H₁ H₂ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    ConnesOneCocycle (matrixModularFlow H₁ h₁) where
  u t := (matrixModUnitary H₂ h₂ t : HSMat n) * (matrixModUnitary H₁ h₁ (-t) : HSMat n)
  cocycle_id s t := by
    have hU2 : (matrixModUnitary H₂ h₂ (s + t) : HSMat n) = (matrixModUnitary H₂ h₂ s : HSMat n) * (matrixModUnitary H₂ h₂ t : HSMat n) := by rw [matrixModUnitary_add]; rfl
    have hU1 : (matrixModUnitary H₁ h₁ (-(s + t)) : HSMat n) = (matrixModUnitary H₁ h₁ (-t) : HSMat n) * (matrixModUnitary H₁ h₁ (-s) : HSMat n) := by rw [neg_add_rev, matrixModUnitary_add]; rfl
    change _ = _ * ((Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H₁ h₁ s)) _)
    rw [hU2, hU1, Unitary.conjStarAlgAut_apply, matrixModUnitary_coe_star]; simp only [mul_assoc]
    rw [← mul_assoc (matrixModUnitary H₁ h₁ (-s) : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ s, one_mul]
  cocycle_zero := by simp [matrixModUnitary]
  unitary_left t := by
    rw [star_mul, matrixModUnitary_coe_star, matrixModUnitary_coe_star, neg_neg, mul_assoc (matrixModUnitary H₂ h₂ t : HSMat n),
      ← mul_assoc (matrixModUnitary H₁ h₁ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ t, one_mul]; simpa using matrixModUnitary_coe_neg_mul H₂ h₂ (-t)
  unitary_right t := by
    rw [star_mul, matrixModUnitary_coe_star, matrixModUnitary_coe_star, neg_neg, mul_assoc (matrixModUnitary H₁ h₁ t : HSMat n),
      ← mul_assoc (matrixModUnitary H₂ h₂ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₂ h₂ t, one_mul]; simpa using matrixModUnitary_coe_neg_mul H₁ h₁ (-t)

theorem matrixConnesCocycle_perturbedFlow {n : ℕ} (H₁ H₂ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    (t : ℝ) (X : HSMat n) : perturbedFlow (matrixConnesCocycle H₁ H₂ h₁ h₂) t X = matrixModularFlow H₂ h₂ t X := by
  dsimp only [perturbedFlow, matrixConnesCocycle]
  change _ * ((Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H₁ h₁ t)) X) * _ = (Unitary.conjStarAlgAut ℂ (HSMat n) (matrixModUnitary H₂ h₂ t)) X
  simp only [Unitary.conjStarAlgAut_apply, star_mul]
  change _ * (_ * X * star (matrixModUnitary H₁ h₁ t : HSMat n)) * (star (matrixModUnitary H₁ h₁ (-t) : HSMat n) * star (matrixModUnitary H₂ h₂ t : HSMat n)) = _ * X * star (matrixModUnitary H₂ h₂ t : HSMat n)
  rw [matrixModUnitary_coe_star, matrixModUnitary_coe_star, matrixModUnitary_coe_star, neg_neg]; simp only [mul_assoc]
  rw [← mul_assoc (matrixModUnitary H₁ h₁ (-t) : HSMat n) (matrixModUnitary H₁ h₁ t : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ t, one_mul,
    ← mul_assoc (matrixModUnitary H₁ h₁ (-t) : HSMat n) (matrixModUnitary H₁ h₁ t : HSMat n), matrixModUnitary_coe_neg_mul H₁ h₁ t, one_mul]
theorem matrixConnesCocycle_intertwines {n : ℕ} (H₁ H₂ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) :
    Intertwines (connesOneCocycleToData (matrixConnesCocycle H₁ H₂ h₁ h₂)) := connesOneCocycleToData_intertwines _
theorem matrixConnesCocycle_chain {n : ℕ} (H₁ H₂ H₃ : HSMat n) (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian) (h₃ : H₃.IsHermitian) (t : ℝ) :
    (matrixConnesCocycle H₂ H₃ h₂ h₃).u t * (matrixConnesCocycle H₁ H₂ h₁ h₂).u t = (matrixConnesCocycle H₁ H₃ h₁ h₃).u t := by
  dsimp only [matrixConnesCocycle]
  rw [mul_assoc (matrixModUnitary H₃ h₃ t : HSMat n), ← mul_assoc (matrixModUnitary H₂ h₂ (-t) : HSMat n), matrixModUnitary_coe_neg_mul H₂ h₂ t, one_mul]
def noncommWitnessH₁ : HSMat 2 := !![1, 0; 0, 0]
def noncommWitnessH₂ : HSMat 2 := !![0, 1; 1, 0]
theorem noncommWitnessH₁_isHermitian : noncommWitnessH₁.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [noncommWitnessH₁]
theorem noncommWitnessH₂_isHermitian : noncommWitnessH₂.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [noncommWitnessH₂]
theorem noncommWitness_noncomm : noncommWitnessH₁ * noncommWitnessH₂ ≠ noncommWitnessH₂ * noncommWitnessH₁ := by
  intro h; have h01 := congrFun (congrFun h 0) 1; simp [noncommWitnessH₁, noncommWitnessH₂, Matrix.mul_apply, Fin.sum_univ_two] at h01
end MatrixModularCocycle

section Bucket3Boundary
open InfoGeometry.Modular.ConnesCocycle InfoGeometry.OperatorAlgebra.OperatorThermodynamics InfoGeometry.OperatorAlgebra.BimoduleCorrespondence

/-- Restrict an `M`-preserving `ModularFlow` on `B(H)` to `M.toStarSubalgebra`. -/
def vnaModularFlow {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (σ : ModularFlow ℂ (H →L[ℂ] H))
    (hM : ∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → σ t T ∈ M) : ModularFlow ℂ M.toStarSubalgebra where
  toFun t :=
    { toFun := fun T => ⟨σ t T.1, hM t T.1 T.2⟩
      map_one' := Subtype.ext (map_one (σ t))
      map_mul' := fun x y => Subtype.ext (map_mul (σ t) x.1 y.1)
      map_zero' := Subtype.ext (map_zero (σ t))
      map_add' := fun x y => Subtype.ext (map_add (σ t) x.1 y.1)
      commutes' := fun c => Subtype.ext (AlgHom.commutes (σ t).toAlgHom c)
      map_star' := fun x => Subtype.ext (map_star (σ t) x.1) }
  map_zero := StarAlgHom.ext fun T => Subtype.ext (flow_zero σ T.1)
  map_add s t T := Subtype.ext (flow_add σ s t T.1)

/-- Normalized positive `ℂ`-linear functional on `B(H)` that is faithful on `M`. -/
def IsNormalizedFaithfulStateOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (eval : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  eval 1 = 1 ∧
    (∀ T : H →L[ℂ] H, (eval (star T * T)).im = 0 ∧ 0 ≤ (eval (star T * T)).re) ∧
    (∀ T : H →L[ℂ] H, T ∈ M → eval (star T * T) = 0 → T = 0)

/-- Faithful normalized positive state on `M` satisfying the bounded continuous KMS strip
condition at `β = 1` for `σ` restricted to `M` (`0 ≤ z.im ≤ 1`, matching `Δ^{-it} · Δ^{it}`). -/
def IsKMSStripStateOn {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) (σ : ModularFlow ℂ (H →L[ℂ] H))
    (hM : ∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → σ t T ∈ M) (eval : (H →L[ℂ] H) →ₗ[ℂ] ℂ) : Prop :=
  IsNormalizedFaithfulStateOn M eval ∧
    (∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → eval (σ t T) = eval T) ∧
    (∃ K : KMSAnalyticBoundary (eval.toAddMonoidHom.comp M.toStarSubalgebra.subtype.toAddMonoidHom)
        (modularFlowToOperatorFlow (vnaModularFlow M σ hM)) 1,
      (∀ A B : M.toStarSubalgebra, ContinuousOn (K.correlation A B) {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1}) ∧
      (∀ A B : M.toStarSubalgebra, ∃ C : ℝ, ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 → ‖K.correlation A B z‖ ≤ C))

/-- `BUCKET 3` open analytic boundary package (`StandardSubspace.lean:42` `TODO: Define the
Tomita conjugation, prove Tomita's theorem, prove the KMS condition`): (i) strongly continuous
`Δ_it` with `Δ_it 0 = id` and `J M J = M'` (`HaagerupStandardForm M`) compatible with `S`,
(ii) `KMSAnalyticBoundary` strip holomorphy/continuity on `M` for `σ t T = Δ^{-it} T Δ^{it}`,
(iii) Connes 1-cocycle existence (`ConnesOneCocycle`) among genuine KMS modular flows on `M`. -/
def TomitaPolarAndKMSBoundary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) (S : StandardSubspace H) : Prop :=
  ∃ (sf : HaagerupStandardForm M) (Δ_it : ℝ → H →ₗᵢ[ℂ] H)
    (σ : ModularFlow ℂ (H →L[ℂ] H)) (eval : (H →L[ℂ] H) →ₗ[ℂ] ℂ)
    (hM : ∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → σ t T ∈ M),
    Δ_it 0 = LinearIsometry.id ∧
    (∀ (s t : ℝ) (ξ : H), Δ_it (s + t) ξ = Δ_it s (Δ_it t ξ)) ∧
    (∀ ξ : H, Continuous (fun t : ℝ => Δ_it t ξ)) ∧
    (∀ (t : ℝ) (T : H →L[ℂ] H),
      σ t T = (Δ_it (-t)).toContinuousLinearMap * T * (Δ_it t).toContinuousLinearMap) ∧
    (∀ (x : H), x ∈ S.toClosedSubmodule.toSubmodule → sf.J x ∈ S.symplComp.toClosedSubmodule.toSubmodule) ∧
    IsKMSStripStateOn M σ hM eval ∧
    (∀ (σ₂ : ModularFlow ℂ (H →L[ℂ] H)) (hM₂ : ∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → σ₂ t T ∈ M)
      (eval₂ : (H →L[ℂ] H) →ₗ[ℂ] ℂ), IsKMSStripStateOn M σ₂ hM₂ eval₂ →
        ∃ c : ConnesOneCocycle σ, (∀ t : ℝ, c.u t ∈ M) ∧
          (∀ (t : ℝ) (T : H →L[ℂ] H), T ∈ M → perturbedFlow c t T = σ₂ t T))

end Bucket3Boundary

end InfoGeometry.OperatorAlgebra.ModularFlowConnesCocycle
