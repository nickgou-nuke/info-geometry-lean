/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Cocycle.ActionCocycle
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.Algebraic.ModularRotorCocycle
import InfoGeometry.Canonical.ProjectiveFoundation
import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import InfoGeometry.Canonical.FiniteDetLineCocycleBridge
import InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Canonical.DeterminantLineBundleBridge
import InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
import InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy
import InfoGeometry.Volume.RadonNikodym
import InfoGeometry.Volume.ConnesCocycle
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatIso
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Tactic

/-!
# Functorial Cocycle Calculus

This module is the volume/Radon-Nikodym/Connes consumer of the abstract
cocycle layer and the top-level categorical synthesis uniting Freed's projective
anomaly framework, projective counting, `G/H` super-Grassmannian geometry,
and determinant / Berezinian line bundle cocycles. The generic primitives live in:

* `InfoGeometry.Cocycle.GroupoidCocycle`;
* `InfoGeometry.Cocycle.LogCocycle`;
* `InfoGeometry.Cocycle.ActionCocycle`;
* `InfoGeometry.Cocycle.Infinitesimal`.

This file provides:

* determinant as a `MulActionCocycle` over the trivial base (`determinantCocycle`)
  and its categorical functor lift (`determinantLineFunctor`);
* scalar RN bridges as additive action cocycles (`rnBridgeAsAdditiveCocycle`);
* Connes cocycle identity as the twisted additive-time cocycle law;
* multiplicative `2`-cocycles as mathlib `H²` classes (`multiplicativeTwoCocycleClass`),
  unifying Freed's `NormTwoCocycle` (`freedCocycleH2Class`), the `U(p, q)` Krein
  central extension (`kreinUnitaryH2Class`), and projective multipliers;
* functorial determinant, Berezinian (`berezinianLineFunctor`), collapsed two-term
  chiral torsion (`collapsedTwoTerm_chiral_bridge`), Quillen/Pfaffian holonomy
  (`detHolonomyFunctor`, `pfaffHolonomyFunctor`), and projective counting exchange-sign
  functors (`projectiveCountingSignFunctor`), synthesized in
  `unified_categorical_freed_grassmannian_det_bridge`.

## Honest Finite-Dimensional Scope Boundary

No von Neumann algebraic Radon-Nikodym theorem is asserted here. The Connes
entry is the already-existing `IsConnesCocycle` interface from
`InfoGeometry.Volume.ConnesCocycle`. Infinite-dimensional Fredholm determinants
and analytic `ζ`-regularized Quillen / Bismut–Freed holonomies on
infinite-dimensional bundles remain outside these finite-dimensional matrix
functors and algebraic cocycles.
-/

noncomputable section

namespace InfoGeometry.Volume.FunctorialCocycleCalculus

open InfoGeometry.Canonical.Algebraic
open InfoGeometry.Canonical.ProjectiveFoundation
open InfoGeometry.Cocycle
open InfoGeometry.Volume.RadonNikodym

/-! ## Determinant as scalar cocycle -/

section Determinant

variable {n R : Type*} [DecidableEq n] [Fintype n] [CommRing R]

/-- Matrix determinant is the basic multiplicative chain-rule cocycle. -/
theorem matrix_det_multiplicative_chain_rule (A B : Matrix n n R) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

section RealLogDeterminant

variable {n : Type*} [DecidableEq n] [Fintype n]

/--
The logarithmic determinant chain rule.

This is the finite-dimensional scalar model for additive log-Jacobians in a
normalizing-flow/Radon-Nikodym chain rule.
-/
theorem matrix_logAbs_det_chain_rule (A B : Matrix n n ℝ)
    (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    Real.log |(A * B).det| = Real.log |A.det| + Real.log |B.det| := by
  rw [Matrix.det_mul, abs_mul]
  exact Real.log_mul (abs_ne_zero.mpr hA) (abs_ne_zero.mpr hB)

end RealLogDeterminant

/-- The determinant on `GL(n,R)` as a multiplicative action cocycle over `PUnit`. -/
def determinantCocycle : MulActionCocycle (Matrix.GeneralLinearGroup n R) PUnit Rˣ :=
  groupHomAsMulActionCocycle Matrix.GeneralLinearGroup.det

@[simp] theorem determinantCocycle_apply (A : Matrix.GeneralLinearGroup n R) (x : PUnit) :
    determinantCocycle (n := n) (R := R) A x = Matrix.GeneralLinearGroup.det A := rfl

/-- Determinant cocycle chain rule on `GL(n,R)`. -/
theorem determinantCocycle_chain_rule (A B : Matrix.GeneralLinearGroup n R) :
    determinantCocycle (n := n) (R := R) (A * B) PUnit.unit =
      determinantCocycle (n := n) (R := R) A PUnit.unit *
        determinantCocycle (n := n) (R := R) B PUnit.unit := by
  simp [determinantCocycle, groupHomAsMulActionCocycle]

end Determinant

/-! ## Scalar RN bridge as logarithmic additive cocycle -/

section RN

variable {A : Type*} [Group A]

/--
A scalar Radon-Nikodym bridge is an additive action cocycle over the trivial
base.
-/
noncomputable def rnBridgeAsAdditiveCocycle (B : HasScalarRNBridge A) :
    AddActionCocycle A PUnit.{1} ℝ where
  toFun a _ := B.rn a
  map_one := by
    intro x
    simp [HasScalarRNBridge.rn, scalarRN]
  map_mul := by
    intro a b x
    exact B.rn_chain_rule a b

/-- The RN bridge chain rule in additive cocycle form. -/
theorem rnBridgeAsAdditiveCocycle_chain_rule (B : HasScalarRNBridge A) (a b : A) :
    rnBridgeAsAdditiveCocycle B (a * b) PUnit.unit =
      rnBridgeAsAdditiveCocycle B a PUnit.unit +
        rnBridgeAsAdditiveCocycle B b PUnit.unit := by
  exact B.rn_chain_rule a b

end RN

/-! ## Connes cocycle as twisted noncommutative cocycle -/

section Connes

open InfoGeometry.Volume.ConnesCocycle

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Existing Connes cocycles are exactly twisted additive-time cocycles. -/
theorem connesCocycle_is_twisted_additive_time_cocycle
    (σ : AdditiveModularFlow (H := H)) (u : ℝ -> AlgebraEnd H) :
    IsConnesCocycle σ u ↔ ∀ s t : ℝ, u (s + t) = u s * σ s (u t) := Iff.rfl

/-- A modular automorphism flow preserves multiplication at each time. -/
theorem modularFlow_preserves_mul
    (σ : AdditiveModularFlow (H := H)) (t : ℝ) (A B : AlgebraEnd H) :
    σ t (A * B) = σ t A * σ t B := by
  exact (σ t).map_mul A B

end Connes

/-! ## Higher cocycles as anomaly/cohomology classes -/

section HigherCocycles

variable {G M : Type} [Group G] [CommGroup M] [MulDistribMulAction G M]

/--
The multiplicative `2`-cocycle identity is the higher chain rule
controlling projective multipliers and central-extension anomalies.
-/
theorem multiplicative_two_cocycle_chain_rule {ω : G × G -> M}
    (hω : groupCohomology.IsMulCocycle₂ ω) (g h j : G) :
    ω (g * h, j) * ω (g, h) = g • ω (h, j) * ω (g, h * j) :=
  hω g h j

/--
A mathlib multiplicative `2`-cocycle determines a canonical `H²` class.

This is the precise cohomological target for the statement that an anomaly is
a nontrivial higher cocycle.
-/
noncomputable def multiplicativeTwoCocycleClass {ω : G × G -> M}
    (hω : groupCohomology.IsMulCocycle₂ ω) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G M) :=
  groupCohomology.H2π (Rep.ofMulDistribMulAction G M)
    (groupCohomology.cocyclesOfIsMulCocycle₂ hω)

/--
The `H²` class of a multiplicative `2`-cocycle vanishes exactly when the
cocycle is a multiplicative coboundary.

This formalizes the normalization/anomaly split:
removable defects are coboundaries; nonzero classes are genuine anomalies.
-/
theorem multiplicativeTwoCocycleClass_eq_zero_iff_isCoboundary {ω : G × G -> M}
    (hω : groupCohomology.IsMulCocycle₂ ω) :
    multiplicativeTwoCocycleClass hω = 0 ↔
      groupCohomology.IsMulCoboundary₂ ω := by
  constructor
  · intro h
    have hm :
        ⇑(groupCohomology.cocyclesOfIsMulCocycle₂ hω) ∈
          groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G M) :=
      (groupCohomology.H2π_eq_zero_iff
        (A := Rep.ofMulDistribMulAction G M)
        (x := groupCohomology.cocyclesOfIsMulCocycle₂ hω)).mp h
    exact groupCohomology.isMulCoboundary₂_of_mem_coboundaries₂ (f := ω) hm
  · intro h
    refine (groupCohomology.H2π_eq_zero_iff
      (A := Rep.ofMulDistribMulAction G M)
      (x := groupCohomology.cocyclesOfIsMulCocycle₂ hω)).mpr ?_
    change (Additive.ofMul ∘ ω) ∈
      groupCohomology.coboundaries₂ (Rep.ofMulDistribMulAction G M)
    exact
      (groupCohomology.coboundariesOfIsMulCoboundary₂ (f := ω) h).property

end HigherCocycles

/-! ## Projective multipliers as central-extension 2-cocycles -/

section ProjectiveMultipliers

variable {K G V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]

local instance : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul := by
    intro g h x
    rfl
  one_smul := by
    intro x
    rfl
  smul_mul := by
    intro g x y
    rfl
  smul_one := by
    intro g
    rfl

/--
The scalar multiplier of a projective representation is the canonical
mathlib multiplicative `2`-cocycle.

This is the owner-file bridge from projective/central-extension language to
the `H²` cocycle calculus above.
-/
theorem projectiveMultiplier_is_mathlib_two_cocycle
    (P : ProjectiveRepresentation K G V) :
    groupCohomology.IsMulCocycle₂
      (fun p : G × G => P.multiplier p.1 p.2) :=
  P.multiplier_isMulCocycle₂

/-- The projective multiplier defines the same canonical `H²` class. -/
noncomputable def projectiveMultiplierClass
    (P : ProjectiveRepresentation K G V) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G Kˣ) :=
  P.multiplierClass (G := G) (K := K) (V := V)

/--
The projective anomaly vanishes exactly when the multiplier is a
multiplicative coboundary.
-/
theorem projectiveMultiplierClass_eq_zero_iff_isCoboundary
    (P : ProjectiveRepresentation K G V) :
    projectiveMultiplierClass (G := G) (K := K) (V := V) P = 0 ↔
      groupCohomology.IsMulCoboundary₂
        (f := fun p : G × G => P.multiplier p.1 p.2) := by
  simpa [projectiveMultiplierClass] using
    (P.multiplierClass_eq_zero_iff_isMulCoboundary₂
      (G := G) (K := K) (V := V))

/--
Equivalently, the projective anomaly vanishes exactly when the attached
central extension splits.
-/
theorem projectiveMultiplierClass_eq_zero_iff_centralExtension_splits
    (P : ProjectiveRepresentation K G V) :
    projectiveMultiplierClass (G := G) (K := K) (V := V) P = 0 ↔
      ∃ s : G →* P.centralExtension,
        Function.RightInverse s (ProjectiveRepresentation.centralExtension.proj (P := P)) := by
  simpa [projectiveMultiplierClass] using
    (ProjectiveRepresentation.centralExtension.multiplierClass_eq_zero_iff_exists_splitSection
      (P := P))

end ProjectiveMultipliers

/-! ## Freed `NormTwoCocycle` & `U(p, q)` Central Extensions in `groupCohomology.H2` -/

section FreedH2Synthesis

variable {G K : Type} [Group G] [Field K]

local instance freedH2TrivialUnitsAction : MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

lemma freedNormTwoCocycle_isMulCocycle₂
    (α : InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    groupCohomology.IsMulCocycle₂ (fun p : G × G => α.c p.1 p.2) := by
  intro g h l
  change α.c (g * h) l * α.c g h = α.c h l * α.c g (h * l)
  rw [mul_comm (α.c (g * h) l) (α.c g h)]
  exact α.cocycle g h l

/-- Canonical `H²` cohomology class of a Freed normalized 2-cocycle `NormTwoCocycle G K`
    via `multiplicativeTwoCocycleClass`. -/
noncomputable def freedCocycleH2Class
    (α : InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    groupCohomology.H2 (Rep.ofMulDistribMulAction G Kˣ) :=
  multiplicativeTwoCocycleClass (freedNormTwoCocycle_isMulCocycle₂ α)

/-- **Freed `H²` Splitting Equivalence:**
    `freedCocycleH2Class α = 0` in `groupCohomology.H2 (Rep.ofMulDistribMulAction G Kˣ)`
    if and only if Freed's central extension `CentralExt G K α` splits via a group
    homomorphism `s : G →* CentralExt G K α`.

    **Scope boundary:** This is an algebraic equivalence for discrete/group-level
    central extensions with `Kˣ` fibers, without analytic continuity or infinite-dimensional
    Fredholm bundle topologies. -/
theorem freedCocycleH2Class_eq_zero_iff_splits
    (α : InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.NormTwoCocycle G K) :
    freedCocycleH2Class α = 0 ↔
      ∃ s : G →* InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt G K α,
        ∀ g : G, InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj (s g) = g := by
  rw [freedCocycleH2Class, multiplicativeTwoCocycleClass_eq_zero_iff_isCoboundary,
    InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.splitting_iff_coboundary α]
  constructor
  · rintro ⟨x, hx⟩
    have hx1 : x 1 = 1 := by
      have h11 := hx 1 1
      change x 1 / x (1 * 1) * x 1 = α.c 1 1 at h11
      rw [one_mul, α.one_left, div_eq_mul_inv, mul_inv_cancel, one_mul] at h11
      exact h11
    refine ⟨fun g => (x g)⁻¹, ?_, ?_⟩
    · simp [hx1]
    · intro g₁ g₂
      have h12 := hx g₁ g₂
      change x g₂ / x (g₁ * g₂) * x g₁ = α.c g₁ g₂ at h12
      rw [← h12, inv_inv, inv_inv, div_eq_mul_inv]
      ac_rfl
  · rintro ⟨lam, _, hcob⟩
    refine ⟨fun g => (lam g)⁻¹, ?_⟩
    intro g h
    change (lam h)⁻¹ / (lam (g * h))⁻¹ * (lam g)⁻¹ = α.c g h
    rw [hcob g h, div_eq_mul_inv, inv_inv]
    ac_rfl

/-- Canonical `H²` class of the finite Krein-Grassmannian central extension on `U(p, q)`
    from `FiniteDetLineCocycleBridge.kreinUnitaryNormTwoCocycle`. -/
noncomputable def kreinUnitaryH2Class (p q : ℕ) :
    groupCohomology.H2
      (Rep.ofMulDistribMulAction
        (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.KreinUnitaryGroup p q) ℂˣ) :=
  freedCocycleH2Class
    (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinUnitaryNormTwoCocycle p q)

/-- Vanishing of `kreinUnitaryH2Class p q` is equivalent to splitting the finite Krein
    central extension `FiniteDetLineCocycleBridge.CentralExt (kreinUnitaryGroupTwoCocycle p q)`. -/
theorem kreinUnitaryH2Class_eq_zero_iff_splits (p q : ℕ) :
    kreinUnitaryH2Class p q = 0 ↔
      ∃ s : InfoGeometry.Canonical.FiniteDetLineCocycleBridge.KreinUnitaryGroup p q →*
          InfoGeometry.Canonical.FiniteDetLineCocycleBridge.CentralExt
            (InfoGeometry.Canonical.FiniteDetLineCocycleBridge.kreinUnitaryGroupTwoCocycle p q),
        ∀ g, (s g).base = g := by
  rw [kreinUnitaryH2Class, freedCocycleH2Class_eq_zero_iff_splits]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨(InfoGeometry.Canonical.FiniteDetLineCocycleBridge.centralExtEquivFreed (p := p)
      (q := q)).symm.toMonoidHom.comp s, ?_⟩
    intro g
    exact hs g
  · rintro ⟨s, hs⟩
    refine ⟨(InfoGeometry.Canonical.FiniteDetLineCocycleBridge.centralExtEquivFreed (p := p)
      (q := q)).toMonoidHom.comp s, ?_⟩
    intro g
    exact hs g

end FreedH2Synthesis

/-! ## Functorial Determinant & Berezinian Line Bundle Interface (`CategoryTheory`) -/

section FunctorialDetBerezinian

open CategoryTheory
open scoped Matrix
open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
open InfoGeometry.Canonical.FiniteDetLineCocycleBridge
open InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
open InfoGeometry.Canonical.DeterminantLineBundleBridge

/-- Functorial determinant line bundle cocycle on `B(GL(n, R))` lifting `determinantCocycle`
    to a `CategoryTheory.Functor`. -/
def determinantLineFunctor (n : ℕ) (R : Type*) [CommRing R] :
    FunctorialLineCocycle (SingleObj (Matrix.GeneralLinearGroup (Fin n) R)) R where
  obj _ := SingleObj.star Rˣ
  map A := Matrix.GeneralLinearGroup.det A
  map_id _ := Matrix.GeneralLinearGroup.det.map_one
  map_comp {x y z} f g := by
    rw [SingleObj.comp_as_mul]
    let f' : Matrix.GeneralLinearGroup (Fin n) R := f
    let g' : Matrix.GeneralLinearGroup (Fin n) R := g
    change Matrix.GeneralLinearGroup.det (g' * f') =
      Matrix.GeneralLinearGroup.det g' * Matrix.GeneralLinearGroup.det f'
    exact Matrix.GeneralLinearGroup.det.map_mul g' f'

theorem determinantLineFunctor_map (n : ℕ) (R : Type*) [CommRing R]
    (A : Matrix.GeneralLinearGroup (Fin n) R) :
    (determinantLineFunctor n R).map (X := SingleObj.star _) (Y := SingleObj.star _) A =
      determinantCocycle (n := Fin n) (R := R) A PUnit.unit :=
  rfl

/-- Berezinian determinant homomorphism `GL(p, K) × GL(q, K) →* Kˣ` sending
    `(U_F, U_B) ↦ det U_F / det U_B`. -/
def berezinianDetHom (p q : ℕ) (K : Type*) [Field K] :
    Matrix.GeneralLinearGroup (Fin p) K × Matrix.GeneralLinearGroup (Fin q) K →* Kˣ where
  toFun U := Matrix.GeneralLinearGroup.det U.1 / Matrix.GeneralLinearGroup.det U.2
  map_one' := by
    change Matrix.GeneralLinearGroup.det (1 : Matrix.GeneralLinearGroup (Fin p) K) /
        Matrix.GeneralLinearGroup.det (1 : Matrix.GeneralLinearGroup (Fin q) K) = 1
    simp
  map_mul' U V := by
    change Matrix.GeneralLinearGroup.det (U.1 * V.1) / Matrix.GeneralLinearGroup.det (U.2 * V.2) =
      (Matrix.GeneralLinearGroup.det U.1 / Matrix.GeneralLinearGroup.det U.2) *
        (Matrix.GeneralLinearGroup.det V.1 / Matrix.GeneralLinearGroup.det V.2)
    rw [map_mul, map_mul, div_mul_div_comm]

/-- Functorial Berezinian line bundle cocycle on `B(GL(p, K) × GL(q, K))`:
    `(U_F, U_B) ↦ det U_F / det U_B`. -/
def berezinianLineFunctor (p q : ℕ) (K : Type*) [Field K] :
    FunctorialLineCocycle
      (SingleObj (Matrix.GeneralLinearGroup (Fin p) K × Matrix.GeneralLinearGroup (Fin q) K)) K where
  obj _ := SingleObj.star Kˣ
  map U := berezinianDetHom p q K U
  map_id _ := (berezinianDetHom p q K).map_one
  map_comp {x y z} f g := by
    rw [SingleObj.comp_as_mul]
    let f' : Matrix.GeneralLinearGroup (Fin p) K × Matrix.GeneralLinearGroup (Fin q) K := f
    let g' : Matrix.GeneralLinearGroup (Fin p) K × Matrix.GeneralLinearGroup (Fin q) K := g
    change berezinianDetHom p q K (g' * f') =
      berezinianDetHom p q K g' * berezinianDetHom p q K f'
    exact (berezinianDetHom p q K).map_mul g' f'

theorem berezinianLineFunctor_map (p q : ℕ) (K : Type*) [Field K]
    (U_F : Matrix.GeneralLinearGroup (Fin p) K)
    (U_B : Matrix.GeneralLinearGroup (Fin q) K) :
    ((singleObjUnit ((berezinianLineFunctor p q K).map
        (X := SingleObj.star _) (Y := SingleObj.star _) (U_F, U_B)) : Kˣ) : K) =
      (U_F : Matrix (Fin p) (Fin p) K).det / (U_B : Matrix (Fin q) (Fin q) K).det := by
  simp [berezinianLineFunctor, berezinianDetHom, Units.val_div_eq_div_val]

/-- Quillen determinant `MulActionCocycle` on `GL(n, R)` over `PUnit`. -/
def quillenDetActionCocycle (n : ℕ) (R : Type*) [CommRing R] :
    MulActionCocycle (Matrix.GeneralLinearGroup (Fin n) R) PUnit Rˣ :=
  determinantCocycle

/-- Berezinian `MulActionCocycle` on `GL(p, K) × GL(q, K)` over `PUnit`. -/
def berezinianDetActionCocycle (p q : ℕ) (K : Type*) [Field K] :
    MulActionCocycle
      (Matrix.GeneralLinearGroup (Fin p) K × Matrix.GeneralLinearGroup (Fin q) K) PUnit Kˣ :=
  groupHomAsMulActionCocycle (berezinianDetHom p q K)

/-- `quillenDetActionCocycle` gives the exact frame-change multiplier of
    `FierzQuillenBerezinianBundleBridge.quillenOverlapSection`. -/
theorem quillenDetActionCocycle_eq_section_multiplier {n : ℕ} {R : Type*} [CommRing R]
    (Ψ₀_bar Ψ : Matrix (Fin n) (Fin n) R) (U : Matrix.GeneralLinearGroup (Fin n) R) :
    quillenOverlapSection Ψ₀_bar (Ψ * (U : Matrix (Fin n) (Fin n) R)) =
      quillenOverlapSection Ψ₀_bar Ψ *
        ((quillenDetActionCocycle n R U PUnit.unit : Rˣ) : R) :=
  quillenOverlapSection_gauge_multiplier Ψ₀_bar Ψ (U : Matrix (Fin n) (Fin n) R)

/-- `berezinianDetActionCocycle` gives the exact frame-change multiplier of
    `FierzQuillenBerezinianBundleBridge.berezinianDiagFiber`. -/
theorem berezinianDetActionCocycle_eq_diagFiber_multiplier {p q : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin p) (Fin p) K) (D : Matrix (Fin q) (Fin q) K)
    (U_F : Matrix.GeneralLinearGroup (Fin p) K)
    (U_B : Matrix.GeneralLinearGroup (Fin q) K) :
    berezinianDiagFiber (A * (U_F : Matrix (Fin p) (Fin p) K))
        (D * (U_B : Matrix (Fin q) (Fin q) K)) =
      berezinianDiagFiber A D *
        ((berezinianDetActionCocycle p q K (U_F, U_B) PUnit.unit : Kˣ) : K) := by
  simp only [berezinianDetActionCocycle, groupHomAsMulActionCocycle_apply, berezinianDetHom,
    MonoidHom.coe_mk, OneHom.coe_mk, Units.val_div_eq_div_val,
    Matrix.GeneralLinearGroup.val_det_apply]
  exact berezinianDiagFiber_gauge_multiplier A (U_F : Matrix (Fin p) (Fin p) K)
    D (U_B : Matrix (Fin q) (Fin q) K)

/-- Additive logarithmic Berezinian descent connecting `berezinianDetActionCocycle`
    over `ℝ` with `matrix_logAbs_det_chain_rule`. -/
theorem berezinianDetActionCocycle_logAbs_chain_rule {p q : ℕ}
    (U₁ U₂ : Matrix.GeneralLinearGroup (Fin p) ℝ × Matrix.GeneralLinearGroup (Fin q) ℝ) :
    (MulActionCocycle.logAbsUnits (berezinianDetActionCocycle p q ℝ)) (U₁ * U₂) PUnit.unit =
      (Real.log |((U₁.1 : Matrix (Fin p) (Fin p) ℝ) *
          (U₂.1 : Matrix (Fin p) (Fin p) ℝ)).det| -
        Real.log |((U₁.2 : Matrix (Fin q) (Fin q) ℝ) *
          (U₂.2 : Matrix (Fin q) (Fin q) ℝ)).det|) ∧
      Real.log |((U₁.1 : Matrix (Fin p) (Fin p) ℝ) *
          (U₂.1 : Matrix (Fin p) (Fin p) ℝ)).det| =
        Real.log |(U₁.1 : Matrix (Fin p) (Fin p) ℝ).det| +
          Real.log |(U₂.1 : Matrix (Fin p) (Fin p) ℝ).det| ∧
      Real.log |((U₁.2 : Matrix (Fin q) (Fin q) ℝ) *
          (U₂.2 : Matrix (Fin q) (Fin q) ℝ)).det| =
        Real.log |(U₁.2 : Matrix (Fin q) (Fin q) ℝ).det| +
          Real.log |(U₂.2 : Matrix (Fin q) (Fin q) ℝ).det| := by
  have hdetF₁ : (U₁.1 : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp U₁.1.isUnit).ne_zero
  have hdetF₂ : (U₂.1 : Matrix (Fin p) (Fin p) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp U₂.1.isUnit).ne_zero
  have hdetB₁ : (U₁.2 : Matrix (Fin q) (Fin q) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp U₁.2.isUnit).ne_zero
  have hdetB₂ : (U₂.2 : Matrix (Fin q) (Fin q) ℝ).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp U₂.2.isUnit).ne_zero
  have hdetF₁₂ : ((U₁.1 : Matrix (Fin p) (Fin p) ℝ) *
      (U₂.1 : Matrix (Fin p) (Fin p) ℝ)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdetF₁ hdetF₂
  have hdetB₁₂ : ((U₁.2 : Matrix (Fin q) (Fin q) ℝ) *
      (U₂.2 : Matrix (Fin q) (Fin q) ℝ)).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdetB₁ hdetB₂
  refine ⟨?_, matrix_logAbs_det_chain_rule _ _ hdetF₁ hdetF₂,
    matrix_logAbs_det_chain_rule _ _ hdetB₁ hdetB₂⟩
  simp only [MulActionCocycle.logAbsUnits, berezinianDetActionCocycle,
    groupHomAsMulActionCocycle_apply, berezinianDetHom, MonoidHom.coe_mk, OneHom.coe_mk,
    Units.val_div_eq_div_val, Matrix.GeneralLinearGroup.val_det_apply]
  rw [Prod.fst_mul, Prod.snd_mul, Units.val_mul, Units.val_mul, abs_div,
    Real.log_div (abs_ne_zero.mpr hdetF₁₂) (abs_ne_zero.mpr hdetB₁₂)]

/-- **Collapsed Two-Term Chiral & Berezinian Torsion Bridge:**
    Connects `DeterminantLineBundleBridge.collapsedTwoTerm` with
    `FiniteDetLineCocycleBridge.chiral_det_equivariant` and
    `FierzQuillenBerezinianBundleBridge.berezinianDiagFiber`:
    1. Under chiral basis changes `(W₀, U₀)` and `(W₁, U₁)`,
       `det(collapsedTwoTerm (W₀ T₀ U₀⁻¹) (W₁ T₁ U₁⁻¹)) =
        (det W₀ · det U₀⁻¹ · det T₀) * star (det W₁ · det U₁⁻¹ · det T₁)`.
    2. Whenever `det T₁ ≠ 0`, `det(collapsedTwoTerm T₀ T₁) = berezinianDiagFiber T₀ (T₁ᴴ)⁻¹`.
    3. When `T₁` is unitary (`T₁ᴴ * T₁ = 1`), `det(collapsedTwoTerm T₀ T₁) = berezinianDiagFiber T₀ T₁`. -/
theorem collapsedTwoTerm_chiral_bridge {m₁ m₂ : ℕ}
    (W₀ T₀ U₀ : Matrix (Fin m₁) (Fin m₁) ℂ)
    (W₁ T₁ U₁ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    (collapsedTwoTerm (W₀ * T₀ * U₀⁻¹) (W₁ * T₁ * U₁⁻¹)).det =
      (W₀.det * U₀.det⁻¹ * T₀.det) * star (W₁.det * U₁.det⁻¹ * T₁.det) ∧
    (T₁.det ≠ 0 →
      (collapsedTwoTerm T₀ T₁).det = berezinianDiagFiber T₀ (T₁ᴴ)⁻¹) ∧
    (T₁ᴴ * T₁ = 1 →
      (collapsedTwoTerm T₀ T₁).det = berezinianDiagFiber T₀ T₁) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(collapsedTwoTerm_torsion_factorization _ _).1,
      chiral_det_equivariant W₀ T₀ U₀, chiral_det_equivariant W₁ T₁ U₁]
  · intro hT₁
    rw [(collapsedTwoTerm_torsion_factorization T₀ T₁).1]
    unfold berezinianDiagFiber
    have hconj : T₁ᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr hT₁
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, Matrix.det_conjTranspose, div_inv_eq_mul]
  · intro hunit
    rw [(collapsedTwoTerm_torsion_factorization T₀ T₁).1]
    unfold berezinianDiagFiber
    have hdet_mul : star T₁.det * T₁.det = 1 := by
      calc star T₁.det * T₁.det = T₁ᴴ.det * T₁.det := by rw [Matrix.det_conjTranspose]
        _ = (T₁ᴴ * T₁).det := (Matrix.det_mul T₁ᴴ T₁).symm
        _ = (1 : Matrix (Fin m₂) (Fin m₂) ℂ).det := by rw [hunit]
        _ = 1 := Matrix.det_one
    have hstar : star T₁.det = (T₁.det)⁻¹ := eq_inv_of_mul_eq_one_left hdet_mul
    rw [hstar, div_eq_mul_inv]

end FunctorialDetBerezinian

/-! ## Holonomy & Projective Counting Functors -/

section HolonomyAndCountingFunctors

open CategoryTheory
open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
open InfoGeometry.Canonical.DeterminantLineBundleBridge
open InfoGeometry.Canonical.ProjectiveFoundation
open InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
open InfoGeometry.Twistor.ProjectiveNullConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationTopology
open InfoGeometry.Twistor.ProjectiveNullUnorderedConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy

private lemma detHolonomy_ne_zero (ξ : ℝ) : detHolonomy ξ ≠ 0 := by
  intro h
  have hn := (holonomy_unitary ξ).1
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

private lemma pfaffHolonomy_ne_zero (ξ : ℝ) : pfaffHolonomy ξ ≠ 0 := by
  intro h
  have hn := (holonomy_unitary ξ).2
  rw [h, norm_zero] at hn
  exact zero_ne_one hn

/-- Determinant holonomy group homomorphism `Multiplicative ℝ →* ℂˣ`
    wrapping `DeterminantLineBundleBridge.detHolonomy`. -/
noncomputable def detHolonomyHom : Multiplicative ℝ →* ℂˣ where
  toFun ξ := Units.mk0 (detHolonomy (Multiplicative.toAdd ξ))
    (detHolonomy_ne_zero (Multiplicative.toAdd ξ))
  map_one' := by
    ext
    change detHolonomy 0 = 1
    simp [detHolonomy]
  map_mul' ξ₁ ξ₂ := by
    ext
    change detHolonomy (Multiplicative.toAdd ξ₁ + Multiplicative.toAdd ξ₂) =
      detHolonomy (Multiplicative.toAdd ξ₁) * detHolonomy (Multiplicative.toAdd ξ₂)
    unfold detHolonomy
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Pfaffian holonomy group homomorphism `Multiplicative ℝ →* ℂˣ`
    wrapping `DeterminantLineBundleBridge.pfaffHolonomy`. -/
noncomputable def pfaffHolonomyHom : Multiplicative ℝ →* ℂˣ where
  toFun ξ := Units.mk0 (pfaffHolonomy (Multiplicative.toAdd ξ))
    (pfaffHolonomy_ne_zero (Multiplicative.toAdd ξ))
  map_one' := by
    ext
    change pfaffHolonomy 0 = 1
    simp [pfaffHolonomy]
  map_mul' ξ₁ ξ₂ := by
    ext
    change pfaffHolonomy (Multiplicative.toAdd ξ₁ + Multiplicative.toAdd ξ₂) =
      pfaffHolonomy (Multiplicative.toAdd ξ₁) * pfaffHolonomy (Multiplicative.toAdd ξ₂)
    unfold pfaffHolonomy
    rw [Complex.ofReal_add, mul_add, Complex.exp_add]

/-- Functorial determinant holonomy line cocycle `B(Multiplicative ℝ) ⥤ B(ℂˣ)`. -/
noncomputable def detHolonomyFunctor :
    FunctorialLineCocycle (SingleObj (Multiplicative ℝ)) ℂ :=
  SingleObj.mapHom (Multiplicative ℝ) ℂˣ detHolonomyHom

/-- Functorial Pfaffian holonomy line cocycle `B(Multiplicative ℝ) ⥤ B(ℂˣ)`. -/
noncomputable def pfaffHolonomyFunctor :
    FunctorialLineCocycle (SingleObj (Multiplicative ℝ)) ℂ :=
  SingleObj.mapHom (Multiplicative ℝ) ℂˣ pfaffHolonomyHom

/-- `pfaffHolonomyFunctor` squares pointwise to `detHolonomyFunctor`. -/
theorem pfaffHolonomyFunctor_sq_eq_detHolonomyFunctor (ξ : ℝ) :
    singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ)) ^ 2 =
      singleObjUnit (detHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ)) := by
  apply Units.ext
  change (pfaffHolonomy ξ) ^ 2 = detHolonomy ξ
  exact pfaffHolonomy_sq_eq_detHolonomy ξ

/-- Witten global anomaly sign flip on `pfaffHolonomyFunctor` under `ξ ↦ ξ + 1`,
    while `detHolonomyFunctor` remains invariant. -/
theorem pfaffHolonomyFunctor_witten_shift (ξ : ℝ) :
    ((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd (ξ + 1))) : ℂˣ) : ℂ) =
      -((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd ξ)) : ℂˣ) : ℂ) ∧
    singleObjUnit (detHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd (ξ + 1))) =
      singleObjUnit (detHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd ξ)) := by
  have hw := witten_global_anomaly_holonomy ξ 1
  refine ⟨?_, ?_⟩
  · change pfaffHolonomy (ξ + 1) = -pfaffHolonomy ξ
    exact hw.2.2
  · apply Units.ext
    change detHolonomy (ξ + (1 : ℤ)) = detHolonomy ξ
    exact hw.1

/-- On integer spectral flows `k : ℤ`, `pfaffHolonomyFunctor` agrees identically with
    `diabolicalDoubleCover.toSignFunctor`. -/
theorem pfaffHolonomyFunctor_int_eq_diabolicalSign (k : ℤ) :
    singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd (k : ℝ))) =
      singleObjUnit (diabolicalDoubleCover.toSignFunctor.map
        (X := ⟨()⟩) (Y := ⟨()⟩) ⟨Multiplicative.ofAdd k, rfl⟩) := by
  have hL : ((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd (k : ℝ))) : ℂˣ) : ℂ) = (-1 : ℂ) ^ k := by
    change pfaffHolonomy (k : ℝ) = (-1 : ℂ) ^ k
    induction k using Int.induction_on with
    | zero => simp [pfaffHolonomy]
    | succ n ih =>
      have hw := (witten_global_anomaly_holonomy (n : ℝ) 1).2.2
      push_cast at ih hw ⊢
      rw [hw, ih, zpow_add₀ (by norm_num), zpow_one]
      ring
    | pred n ih =>
      have hw := (witten_global_anomaly_holonomy (-(n : ℝ) - 1) 1).2.2
      have hsub : -(n : ℝ) - 1 + 1 = (-(n : ℤ) : ℝ) := by push_cast; ring
      rw [hsub] at hw
      have ih' : pfaffHolonomy (-(n : ℤ) : ℝ) = (-1 : ℂ) ^ (-n : ℤ) := ih
      have hstep : pfaffHolonomy (-(n : ℝ) - 1) = -(-1 : ℂ) ^ (-n : ℤ) := by
        rw [← ih', hw, neg_neg]
      push_cast
      rw [hstep, show (-n - 1 : ℤ) = (-n : ℤ) + (-1 : ℤ) by ring,
        zpow_add₀ (by norm_num)]
      norm_num
  have hR : ((singleObjUnit (diabolicalDoubleCover.toSignFunctor.map
        (X := ⟨()⟩) (Y := ⟨()⟩) ⟨Multiplicative.ofAdd k, rfl⟩) : ℂˣ) : ℂ) =
      (-1 : ℂ) ^ k := by
    change (Int.castRingHom ℂ)
        ((signOfZMod2Hom (Multiplicative.ofAdd ((k : ℤ) : ZMod 2)) : ℤˣ) : ℤ) = (-1 : ℂ) ^ k
    rw [eq_intCast, signOfZMod2Hom_coe]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hz : ((m + m : ℤ) : ZMod 2) = 0 := by
        rw [← two_mul, Int.cast_mul, Int.cast_ofNat, h2, zero_mul]
      rw [hz, ZMod.val_zero, pow_zero, Int.cast_one, ← two_mul, zpow_mul]
      norm_num
    · have hz : ((2 * m + 1 : ℤ) : ZMod 2) = 1 := by
        rw [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h2, zero_mul, zero_add]
      rw [hz, ZMod.val_one, pow_one, Int.cast_neg, Int.cast_one, zpow_add₀ (by norm_num),
        zpow_mul]
      norm_num
  exact Units.ext (hL.trans hR.symm)

/-- Genus-1 half-period flat-bundle holonomy ratio at order 4 connected to `pfaffHolonomyFunctor`,
    `detHolonomyFunctor`, and `DeterminantLineBundleBridge.spinStructure_holonomy_ratio_order_four`. -/
theorem flatBundleHolonomy_pfaff_order_four (s t p q : ℤ) :
    let u : ℝ := (p : ℝ) / 2
    let v : ℝ := (q : ℝ) / 2
    flatBundleHolonomyPhase s t u v ^ 4 = 1 ∧
      (flatBundleHolonomyPhase s t u v ^ 2 =
        ((singleObjUnit (pfaffHolonomyFunctor.map
          (X := SingleObj.star _) (Y := SingleObj.star _)
          (Multiplicative.ofAdd (-((s * q - t * p : ℤ) : ℝ)))) : ℂˣ) : ℂ) ∧
        singleObjUnit (detHolonomyFunctor.map
          (X := SingleObj.star _) (Y := SingleObj.star _)
          (Multiplicative.ofAdd (-((s * q - t * p : ℤ) : ℝ)))) = 1) := by
  intro u v
  refine ⟨spinStructure_holonomy_ratio_order_four s t p q, ?_, ?_⟩
  · unfold flatBundleHolonomyPhase
    rw [mul_pow]
    have hsign : ((-1 : ℂ) ^ (s + t + s * t)) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
      norm_num
    have hexp : Complex.exp (Real.pi * Complex.I * ((s : ℝ) * v - (t : ℝ) * u)) ^ 2 =
        pfaffHolonomy (-((s * q - t * p : ℤ) : ℝ)) := by
      rw [← Complex.exp_nat_mul]
      unfold pfaffHolonomy
      congr 1
      dsimp [u, v]
      push_cast
      ring
    rw [hsign, one_mul, hexp]
    rfl
  · apply Units.ext
    change detHolonomy (-((s * q - t * p : ℤ) : ℝ)) = 1
    unfold detHolonomy
    rw [Complex.ofReal_neg, Complex.ofReal_intCast,
      show -2 * (Real.pi : ℂ) * Complex.I * -((s * q - t * p : ℤ) : ℂ) =
        ((s * q - t * p : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]

/-- Functorial exchange-sign line cocycle for projective null configurations, wrapping
    `ProjectiveNullConfigurationDeckMonodromy.unorderedConfigurationSignDoubleCover.toSignFunctor`. -/
noncomputable def projectiveCountingSignFunctor
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n) (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    FunctorialLineCocycle
      (CatObj
        (classifyingGroupoid
          (@FundamentalGroup (Unordered Q n)
            (unorderedConfigurationTopology Q n) (Quotient.mk' p))))
      ℂ :=
  (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).toSignFunctor

theorem projectiveCountingSignFunctor_eq_exchangeSign
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n) (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    (projectiveCountingSignFunctor Q n hLC hT2 p).map (X := ⟨()⟩) (Y := ⟨()⟩) ⟨gamma, rfl⟩ =
      unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma :=
  rfl

end HolonomyAndCountingFunctors

/-! ## Master Categorical & Cocycle Synthesis (`unified_categorical_freed_grassmannian_det_bridge`) -/

section UnifiedCategoricalSynthesis

open CategoryTheory
open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
open InfoGeometry.Canonical.FiniteDetLineCocycleBridge
open InfoGeometry.Canonical.FierzQuillenBerezinianBundleBridge
open InfoGeometry.Canonical.DeterminantLineBundleBridge
open InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
open InfoGeometry.Twistor.ProjectiveNullConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationTopology
open InfoGeometry.Twistor.ProjectiveNullUnorderedConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy

local instance unifiedTrivialUnitsAction (G K : Type) [Group G] [Field K] :
    MulDistribMulAction G Kˣ where
  smul := fun _ x => x
  mul_smul _ _ _ := rfl
  one_smul _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

/-- **Unified Categorical Freed–Grassmannian–Determinant Bridge:**
    Synthesizes in one coherent `CategoryTheory` theorem:
    1. **Functorial Descent (`α ≅ π ⋙ β`):** Any `FunctorialDescent η` trivializes
       fibers `α.map f = η.hom.app x * (η.hom.app y)⁻¹` along vertical arrows (`π.map f = eqToHom _`).
    2. **`ZMod 2` Double-Cover Trivialization as `NatIso`:** `IsDoubleCoverTrivial D`
       is equivalent to a natural isomorphism between `D.toFunctor` and the constant trivial functor.
    3. **Homogeneous `U(p, q)` Quillen Line Functor:** Restricting `upqActionLineFunctor`
       to the basepoint stabilizer `U(p) × U(q)` recovers `upqDetLineFunctor`.
    4. **Super-Grassmannian `OSp_even` Berezinian Functors & Reflection Double Cover:**
       `ospBerezinianLineFunctor` assigns the real determinant ratio `det A_U / det D_U`
       (which equals `+1` on connected `U(N) × U(B) ≤ SO(2N) × Sp(2B, ℝ)`), while
       `ospHolomorphicBerezinianLineFunctor` gives the genuinely nontrivial holomorphic `ℂˣ`
       Berezinian character `det_ℂ(ospComplexifyBlock A_U) / det_ℂ(ospComplexifyBlock D_U)`
       (`ospHolomorphicBerezinianLineFunctor_nontrivial`), and odd `det = -1` reflections
       in `GL(p, ℝ) × GL(q, ℝ)` / `O(2N) \ SO(2N)` flip sign via `frameReflectionDoubleCover`.
    5. **Determinant & Pfaffian Holonomy Functors + Spin-Structure Order-4 Phase:**
       `pfaffHolonomyFunctor` squares to `detHolonomyFunctor`, flips sign by `-1` at `ξ ↦ ξ + 1`
       (Witten global anomaly), and matches `flatBundleHolonomyPhase` at order 4.
    6. **Projective Null-Configuration Exchange Sign Functor:** `projectiveCountingSignFunctor`
       evaluates to `unorderedConfigurationExchangeSignHom` (`∈ {±1} ⊂ ℂˣ`).
    7. **Cohomological Anomaly Splitting (`H²`):** `freedCocycleH2Class α = 0` iff
       `CentralExt G K α` splits, and `kreinUnitaryH2Class p q` realizes the `U(p, q)`
       central-extension class in `groupCohomology.H2`.

    **Honest Finite-Dimensional Scope Boundary:**
    All matrix, Grassmannian, and holonomy functors here are finite-dimensional algebraic
    or discrete/group-level constructions; infinite-dimensional Fredholm determinants and
    analytic `ζ`-regularized Quillen / Bismut–Freed holonomies on infinite-dimensional bundles
    remain outside this theorem's scope. -/
theorem unified_categorical_freed_grassmannian_det_bridge
    {C D : Type*} [Category C] [Category D]
    {π : C ⥤ D} {R_line : Type*} [CommRing R_line]
    {α_line : FunctorialLineCocycle C R_line} {β_line : FunctorialLineCocycle D R_line}
    (η : FunctorialDescent π α_line β_line)
    {x y : C} (f : x ⟶ y) (hobj : π.obj x = π.obj y) (hf : π.map f = eqToHom hobj)
    {X_dc : SmallGroupoid} (DC : DoubleCover X_dc)
    (p q N B : ℕ) (h_upq : blockUnitarySubgroup p q) (h_osp : ospUnitarySubgroup N B)
    (ξ : ℝ) (s t p_hol q_hol : ℤ)
    {K_cfg V_cfg : Type*} [Field K_cfg] [AddCommGroup V_cfg] [Module K_cfg V_cfg]
    [TopologicalSpace V_cfg]
    (Q_cfg : QuadraticForm K_cfg V_cfg) (n_cfg : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q_cfg n_cfg) (orderedConfigurationTopology Q_cfg n_cfg))
    (hT2 : @T2Space (Ordered Q_cfg n_cfg) (orderedConfigurationTopology Q_cfg n_cfg))
    (p_cfg : Ordered Q_cfg n_cfg)
    (gamma_cfg : @FundamentalGroup (Unordered Q_cfg n_cfg)
      (unorderedConfigurationTopology Q_cfg n_cfg) (Quotient.mk' p_cfg))
    {G_coh K_coh : Type} [Group G_coh] [Field K_coh]
    (α_coh : NormTwoCocycle G_coh K_coh) :
    (singleObjUnit (α_line.map f) =
      singleObjUnit (η.hom.app x) * (singleObjUnit (η.hom.app y))⁻¹) ∧
    (IsDoubleCoverTrivial DC ↔
      Nonempty (DC.toFunctor ≅ (Functor.const (CatObj X_dc)).obj
        (SingleObj.star (Multiplicative (ZMod 2))))) ∧
    ((associatedActionLineFunctor (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q))
        (upqActionLineFunctor p q)).map
      (show (SingleObj.star
          (MulAction.stabilizer (KreinUnitaryGroup p q)
            (InfoGeometry.Core.quotientBasepoint (blockUnitarySubgroup p q)))) ⟶
          (SingleObj.star _) from ⟨h_upq.1, by rw [upq_stabilizer_eq]; exact h_upq.2⟩) =
      (upqDetLineFunctor p q).map (X := SingleObj.star _) (Y := SingleObj.star _) h_upq) ∧
    (((ospBerezinianLineFunctor N B).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h_osp : ℝˣ).val =
      h_osp.1.1.toBlocks₁₁.det / h_osp.1.1.toBlocks₂₂.det) ∧
    (((singleObjUnit ((ospHolomorphicBerezinianLineFunctor N B).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h_osp) : ℂˣ) : ℂ) =
      (ospComplexifyBlock h_osp.1.1.toBlocks₁₁).det /
        (ospComplexifyBlock h_osp.1.1.toBlocks₂₂).det) ∧
    (∃ h₁ : ospUnitarySubgroup 1 1,
      (ospHolomorphicBerezinianLineFunctor 1 1).map
        (X := SingleObj.star _) (Y := SingleObj.star _) h₁ ≠ (1 : ℂˣ)) ∧
    (((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ))) ^ 2 =
      singleObjUnit (detHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd ξ))) ∧
      ((singleObjUnit (pfaffHolonomyFunctor.map
        (X := SingleObj.star _) (Y := SingleObj.star _)
        (Multiplicative.ofAdd (ξ + 1))) : ℂˣ) : ℂ) =
        -((singleObjUnit (pfaffHolonomyFunctor.map
          (X := SingleObj.star _) (Y := SingleObj.star _)
          (Multiplicative.ofAdd ξ)) : ℂˣ) : ℂ)) ∧
    flatBundleHolonomyPhase s t ((p_hol : ℝ) / 2) ((q_hol : ℝ) / 2) ^ 4 = 1 ∧
    ((projectiveCountingSignFunctor Q_cfg n_cfg hLC hT2 p_cfg).map
        (X := ⟨()⟩) (Y := ⟨()⟩) ⟨gamma_cfg, rfl⟩ =
      unorderedConfigurationExchangeSignHom Q_cfg n_cfg hLC hT2 p_cfg gamma_cfg ∧
      (unorderedConfigurationExchangeSignHom Q_cfg n_cfg hLC hT2 p_cfg gamma_cfg) ^ 2 = 1) ∧
    (freedCocycleH2Class α_coh = 0 ↔
      ∃ sec : G_coh →* InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt G_coh K_coh α_coh,
        ∀ g : G_coh, InfoGeometry.Canonical.FreedProjectiveAnomalyBridge.CentralExt.proj (sec g) = g) ∧
    (kreinUnitaryH2Class p q = 0 ↔
      ∃ secK : KreinUnitaryGroup p q →*
          InfoGeometry.Canonical.FiniteDetLineCocycleBridge.CentralExt
            (kreinUnitaryGroupTwoCocycle p q),
        ∀ g, (secK g).base = g) := by
  refine ⟨functorialDescent_trivializes_fibers η f hobj hf,
    isDoubleCoverTrivial_iff_natIso DC,
    upqActionLineFunctor_stabilizer_eq p q h_upq,
    rfl,
    rfl,
    ospHolomorphicBerezinianLineFunctor_nontrivial,
    ⟨pfaffHolonomyFunctor_sq_eq_detHolonomyFunctor ξ,
      (pfaffHolonomyFunctor_witten_shift ξ).1⟩,
    spinStructure_holonomy_ratio_order_four s t p_hol q_hol,
    ⟨rfl, unorderedConfigurationExchangeSignHom_sq_eq_one Q_cfg n_cfg hLC hT2 p_cfg gamma_cfg⟩,
    freedCocycleH2Class_eq_zero_iff_splits α_coh,
    kreinUnitaryH2Class_eq_zero_iff_splits p q⟩

/-- Noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_functorial_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Canonical.FiniteDetLineCocycleBridge.mat2R_noncomm_witness

/-- Noncommutativity witness in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_functorial_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  InfoGeometry.Canonical.FiniteDetLineCocycleBridge.mat2C_noncomm_witness

end UnifiedCategoricalSynthesis

end InfoGeometry.Volume.FunctorialCocycleCalculus
