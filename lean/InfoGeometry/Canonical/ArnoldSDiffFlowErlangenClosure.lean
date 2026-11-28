/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.SmoothDiffeomorphismDensityOrbit
import InfoGeometry.Canonical.ArnoldInformationGeometry
import InfoGeometry.Canonical.LieFlowLogJacobianBridge
import InfoGeometry.Canonical.LieFlowDilatonSymFactorization
import InfoGeometry.Canonical.OperatorErlangenGaloisConnection
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov
import InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
import InfoGeometry.Erlangen.InvariantGeometry
import InfoGeometry.Projective.KleinErlangenProgramGroupsAndProjectiveTransfer
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Arnold's SDiff, Flow Conjugation, and Klein's Erlangen Closure

This standalone bridge module connects:
1. Smooth diffeomorphism groups (`smoothDiffeomorphismSubgroup E`) acting on measures
   (`SmoothDiffeomorphismDensityOrbit`), vector fields (`E → E`) by Fréchet pushforward,
   and 1-parameter flows (`Multiplicative ℝ →* G`) by conjugation (`(φ · Φ)(t) = φ Φ(t) φ⁻¹`);
2. The `HasDerivAt` equivariance law at `t = 0` intertwining flow conjugation with
   vector-field pushforward, instantiated on `ArnoldInformationGeometry.smoothFlowHom s`;
3. General Erlangen Galois connections (`erlangenStabilizer`, `erlangenInvariants`,
   `erlangenClosure`), Klein's `§2`/`§4`/`§5` principles (`klein_abbildung_symmetry_conjugation`,
   `klein_sec2_sdiff_flow_adjoining_equiv`, `klein_sec5_measure_orbit_kernel_eq_normalCore`),
   `sdiff_erlangen_closure_of_volume_invariant_flows`, and the subordination/quotient chain
   `Sym_{SDiff}(Φₛ) ≤ SDiff(Space, volume) ≤ Diff(Space)` with explicit homogeneous-space
   orbit equivalences (`MulAction.orbitEquivQuotientStabilizer`);
4. Distribution/foliation normalizer vs. pointwise symmetry (`vectorFieldFamilySymmetry <
   distributionNormalizer` strictly separated by spatial scaling);
5. Native alternating `k`-form pushforward `MulAction`, strict contactomorphisms (`Cont(E, αₛ)`),
   4-step Klein subordination (`Sym_{SDiff}(Φₛ) ∩ Cont(αₛ) ≤ SDiff ∩ Cont(αₛ) ≤ SDiff ≤ Diff`),
   and strict separation from Euclidean isometries (`Isom(Space)`);
6. The scale/dilaton short exact sequence `SDiff(E, μ) ⊴ Diff_{scale}(E, μ) ↠ ℝ≥0ˣ` bridged to
   `LieFlowLogJacobian` and `LieFlowDilatonSymFactorization`, proved constructively via `chiDil`
   on any positive finite-measure witness set without `Classical.choice`, with finite-measure
   collapse vs. strict separation `SDiff(Space, volume) < Diff_{scale}(Space, volume)` via
   `dilationDiffeo`;
7. Infinitesimal vector-field Lie brackets `[X, Y]`, `ker(ad_X)`, general smooth pushforward
   naturality `φ • [X, Y] = [φ • X, φ • Y]` via `ContDiffAt.isSymmSndFDerivAt`, concrete
   `sl₂(ℝ)` and 3-level nested bracket noncommutativity obstructions, and Klein Fn. 8
   forward-semigroup irreversibility inside `SDiff(Space, volume)`;
8. Ray / conformal time-reparametrization normalizers `rayNormalizer`, constructive `rayScaleHom`,
   `flowRayNormalizer`, and the Beltrami ray-reversal witness `flipXYDiffeo`;
9. General Klein 1893 Footnote 8 separation (`forwardFlowSubmonoid` / `strictForwardFlowSet` vs.
   `klein_fn8_finite_mul_closed_has_one_and_inv` and `klein_fn8_infinite_perm_countermodel`);
10. `ArnoldInformationGeometry.smoothFlowHom s` symmetry instantiations (`flow_range_le_symmetrySubgroup`,
    `smoothFlowHom_range_le_vectorFieldSymmetrySubgroup`, `contactVolume_flow_pullback`, and
    `smoothFlowHom_self_stabilizing_volume_and_helicity`);
11. Genuine `LieRing` and `LieAlgebra ℝ` structures on `smoothVectorFieldSubmodule E`,
    pushforward `LieEquiv` (`pushforwardSmoothLieEquiv`), and `infinitesimalSymmetryLieSubalgebra`;
12. Divergence-free `sdiffLieSubalgebra` (`𝔰𝔡𝔦𝔣𝔣`) and Killing `killingLieSubalgebra` (`𝔦𝔰𝔬𝔪`) on
    `Space = Fin 3 → ℝ` with strict subordination `killingLieSubalgebra < sdiffLieSubalgebra`;
13. Infinitesimal flow-differentiation Lie derivative `d/dt|_{t=0} (smoothFlowHom s t • Y) = [Y, vₛ]`;
14. Direct unification with `SouriauCoadjointOrbitBridge` (`coadjointDualAction`, `beltramiPointDual`,
    `sdiffKineticMetric`, KKS/coadjoint Jacobi closure, nontrivial Beltrami KKS form, QGT, and
    Onsager–Casimir reciprocity on `sdiffLieSubalgebra`).

No infinite-dimensional Lie-groupoid manifold structure or PDE global-existence axioms are
assumed; all declarations are kernel-checked on top of Mathlib and existing repository owners.
-/

noncomputable section

namespace InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure

open MeasureTheory
open scoped ContDiff
open InfoGeometry.Canonical.NavierStokesShearReconstruction
open InfoGeometry.Canonical.ArnoldBeltramiFlow
open InfoGeometry.Canonical.ArnoldInformationGeometry
open InfoGeometry.Canonical.OperatorErlangenFixedPoints
open InfoGeometry.Erlangen.InvariantGeometry
open InfoGeometry.Projective.KleinErlangenProgramGroupsAndProjectiveTransfer

/-! ## 1. Non-Commutativity Ground Witness in `smoothDiffeomorphismSubgroup Space` -/

section NoncommutativityWitness

/-- Explicit smooth shear `(x₀, x₁, x₂) ↦ (x₀ + x₁, x₁, x₂)` on `Space = Fin 3 → ℝ`. -/
def shearXYHomeomorph : Space ≃ₜ Space where
  toFun x := ![x 0 + x 1, x 1, x 2]
  invFun x := ![x 0 - x 1, x 1, x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

/-- Explicit smooth shear `(x₀, x₁, x₂) ↦ (x₀, x₁ + x₀, x₂)` on `Space = Fin 3 → ℝ`. -/
def shearYXHomeomorph : Space ≃ₜ Space where
  toFun x := ![x 0, x 1 + x 0, x 2]
  invFun x := ![x 0, x 1 - x 0, x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

/-- `shearXYHomeomorph` as an element of `smoothDiffeomorphismSubgroup Space`. -/
def shearXYDiffeo : smoothDiffeomorphismSubgroup Space :=
  ⟨shearXYHomeomorph,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [shearXYHomeomorph] <;> fun_prop,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [shearXYHomeomorph] <;> fun_prop⟩

/-- `shearYXHomeomorph` as an element of `smoothDiffeomorphismSubgroup Space`. -/
def shearYXDiffeo : smoothDiffeomorphismSubgroup Space :=
  ⟨shearYXHomeomorph,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [shearYXHomeomorph] <;> fun_prop,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [shearYXHomeomorph] <;> fun_prop⟩

/-- Non-commutativity ground witness inside `smoothDiffeomorphismSubgroup Space`. -/
theorem smoothDiffeomorphismSubgroup_space_noncomm :
    ∃ φ ψ : smoothDiffeomorphismSubgroup Space, φ * ψ ≠ ψ * φ := by
  refine ⟨shearXYDiffeo, shearYXDiffeo, ?_⟩
  intro h
  have hval := congrArg (fun g : smoothDiffeomorphismSubgroup Space => g.val ![1, 0, 0] 0) h
  have hlhs : (shearXYDiffeo * shearYXDiffeo).val ![1, 0, 0] 0 = 2 := by
    change shearXYHomeomorph (shearYXHomeomorph ![1, 0, 0]) 0 = 2
    norm_num [shearXYHomeomorph, shearYXHomeomorph]
  have hrhs : (shearYXDiffeo * shearXYDiffeo).val ![1, 0, 0] 0 = 1 := by
    change shearYXHomeomorph (shearXYHomeomorph ![1, 0, 0]) 0 = 1
    norm_num [shearXYHomeomorph, shearYXHomeomorph]
  rw [hlhs, hrhs] at hval
  norm_num at hval

/-- Explicit non-commutativity ground witness on `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem matrix3R_not_commute :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 (1 : ℝ), Matrix.single 1 0 (1 : ℝ), ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Matrix.single_apply] at h00

end NoncommutativityWitness

/-! ## 2. Vector-Field Fréchet Pushforward `MulAction` (R1) -/

section VectorFieldPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fréchet pushforward of a vector field `X : E → E` along a smooth diffeomorphism `φ`:
`(φ_* X)(y) = (Dφ)_{φ⁻¹ y} (X (φ⁻¹ y))`. -/
def pushforwardVectorField (φ : smoothDiffeomorphismSubgroup E) (X : E → E) : E → E :=
  fun y => fderiv ℝ (φ.val : E → E) (φ.val.symm y) (X (φ.val.symm y))

/-- High-priority `SMul` instance so `(φ • X)` on `E → E` uses Fréchet pushforward rather than
pointwise target evaluation. -/
instance (priority := 2000) smoothDiffeomorphismVectorFieldSMul :
    SMul (smoothDiffeomorphismSubgroup E) (E → E) where
  smul := pushforwardVectorField

/-- `smoothDiffeomorphismSubgroup E` acts on vector fields `E → E` by Fréchet pushforward. -/
instance (priority := 2000) smoothDiffeomorphismVectorFieldAction :
    MulAction (smoothDiffeomorphismSubgroup E) (E → E) where
  toSMul := smoothDiffeomorphismVectorFieldSMul
  one_smul X := by
    funext y
    change fderiv ℝ (id : E → E) y (X y) = X y
    simp
  mul_smul φ ψ X := by
    funext y
    change fderiv ℝ (φ.val ∘ ψ.val : E → E) (ψ.val.symm (φ.val.symm y))
        (X (ψ.val.symm (φ.val.symm y))) =
      fderiv ℝ (φ.val : E → E) (φ.val.symm y)
        (fderiv ℝ (ψ.val : E → E) (ψ.val.symm (φ.val.symm y))
          (X (ψ.val.symm (φ.val.symm y))))
    have hφ : DifferentiableAt ℝ (φ.val : E → E) (ψ.val (ψ.val.symm (φ.val.symm y))) :=
      (φ.property.1.differentiable (by simp)).differentiableAt
    have hψ : DifferentiableAt ℝ (ψ.val : E → E) (ψ.val.symm (φ.val.symm y)) :=
      (ψ.property.1.differentiable (by simp)).differentiableAt
    rw [fderiv_comp (ψ.val.symm (φ.val.symm y)) hφ hψ, ContinuousLinearMap.comp_apply,
      ψ.val.apply_symm_apply (φ.val.symm y)]

@[simp] theorem pushforwardVectorField_smul_eq
    (φ : smoothDiffeomorphismSubgroup E) (X : E → E) (y : E) :
    (φ • X) y = fderiv ℝ (φ.val : E → E) (φ.val.symm y) (X (φ.val.symm y)) := rfl

@[simp] theorem pushforwardVectorField_apply_map
    (φ : smoothDiffeomorphismSubgroup E) (X : E → E) (x : E) :
    (φ • X) (φ.val x) = fderiv ℝ (φ.val : E → E) x (X x) := by
  rw [pushforwardVectorField_smul_eq, φ.val.symm_apply_apply]

end VectorFieldPushforward

/-! ## 3. Flow Conjugation `MulAction` and `HasDerivAt` Equivariance at `t = 0` (R2) -/

section FlowConjugation

/-- Conjugation action of `G` on 1-parameter subgroups `Multiplicative ℝ →* G`. -/
def conjFlow {G : Type*} [Group G] (g : G) (Φ : Multiplicative ℝ →* G) :
    Multiplicative ℝ →* G :=
  (MulAut.conj g).toMonoidHom.comp Φ

/-- `G` acts on 1-parameter flows `Multiplicative ℝ →* G` by group conjugation. -/
instance flowConjugationAction {G : Type*} [Group G] :
    MulAction G (Multiplicative ℝ →* G) where
  smul := conjFlow
  one_smul Φ := by
    apply DFunLike.ext
    intro t
    change conjFlow (1 : G) Φ t = Φ t
    simp [conjFlow]
  mul_smul g h Φ := by
    apply DFunLike.ext
    intro t
    change conjFlow (g * h) Φ t = conjFlow g (conjFlow h Φ) t
    simp [conjFlow, mul_assoc]

@[simp] theorem flowConjugation_apply {G : Type*} [Group G]
    (g : G) (Φ : Multiplicative ℝ →* G) (t : Multiplicative ℝ) :
    (g • Φ) t = g * Φ t * g⁻¹ := rfl

section DerivativeEquivariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Flow Conjugation Derivative Equivariance at `t = 0`**: differentiating the conjugated
1-parameter diffeomorphism flow `(φ • Φ)(t)(y) = φ(Φ(t)(φ⁻¹(y)))` at `t = 0` yields the
Fréchet pushforward `(φ • X)(y)`. -/
theorem hasDerivAt_conjFlow_zero
    (φ : smoothDiffeomorphismSubgroup E)
    (Φ : Multiplicative ℝ →* smoothDiffeomorphismSubgroup E)
    (X : E → E) (y : E)
    (hΦ : HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val (φ.val.symm y))
      (X (φ.val.symm y)) 0) :
    HasDerivAt (fun t : ℝ => ((φ • Φ) (Multiplicative.ofAdd t)).val y) ((φ • X) y) 0 := by
  have h0 : (Φ (Multiplicative.ofAdd (0 : ℝ))).val (φ.val.symm y) = φ.val.symm y := by
    change (Φ (1 : Multiplicative ℝ)).val (φ.val.symm y) = φ.val.symm y
    rw [Φ.map_one]
    rfl
  have hφ : HasFDerivAt (φ.val : E → E) (fderiv ℝ (φ.val : E → E) (φ.val.symm y))
      ((Φ (Multiplicative.ofAdd (0 : ℝ))).val (φ.val.symm y)) := by
    rw [h0]
    exact (φ.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp :
      HasDerivAt (fun t : ℝ => φ.val ((Φ (Multiplicative.ofAdd t)).val (φ.val.symm y)))
        ((fderiv ℝ (φ.val : E → E) (φ.val.symm y)) (X (φ.val.symm y))) 0 :=
    hφ.comp_hasDerivAt (0 : ℝ) hΦ
  rw [pushforwardVectorField_smul_eq]
  simpa [flowConjugation_apply] using hcomp

/-- `deriv` form of flow conjugation equivariance at `t = 0`. -/
theorem deriv_conjFlow_zero
    (φ : smoothDiffeomorphismSubgroup E)
    (Φ : Multiplicative ℝ →* smoothDiffeomorphismSubgroup E)
    (X : E → E) (y : E)
    (hΦ : HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val (φ.val.symm y))
      (X (φ.val.symm y)) 0) :
    deriv (fun t : ℝ => ((φ • Φ) (Multiplicative.ofAdd t)).val y) 0 = (φ • X) y :=
  (hasDerivAt_conjFlow_zero φ Φ X y hΦ).deriv

end DerivativeEquivariance

/-- Concrete infinitesimal generator check for `ArnoldInformationGeometry.smoothFlowHom s` at `t = 0`. -/
theorem hasDerivAt_smoothFlowHom_zero (s : ℝ) (x : Space) :
    HasDerivAt (fun t : ℝ => (smoothFlowHom s (Multiplicative.ofAdd t)).val x)
      (velocity s x) 0 := by
  have hflow := hasDerivAt_flow s 0 x
  rw [flow_zero] at hflow
  simpa [smoothFlowHom, flowHom, flowHomeomorph, flowEquiv] using hflow

/-- Concrete conjugated Beltrami flow derivative equivariance at `t = 0`. -/
theorem hasDerivAt_conj_smoothFlowHom_zero
    (s : ℝ) (φ : smoothDiffeomorphismSubgroup Space) (y : Space) :
    HasDerivAt (fun t : ℝ => ((φ • smoothFlowHom s) (Multiplicative.ofAdd t)).val y)
      ((φ • velocity s) y) 0 :=
  hasDerivAt_conjFlow_zero φ (smoothFlowHom s) (velocity s) y
    (hasDerivAt_smoothFlowHom_zero s (φ.val.symm y))

end FlowConjugation

/-! ## 4. General Erlangen Galois Closure, Symmetry Subgroups, & Klein Transfer (R3a) -/

section ErlangenGaloisAndSymmetry

section GeneralGalois

variable {G X : Type*} [Group G] [MulAction G X]

/-- Erlangen stabilizer of an arbitrary set of geometric invariants `S : Set X`. -/
def erlangenStabilizer (S : Set X) : Subgroup G where
  carrier := {g | ∀ x ∈ S, g • x = x}
  one_mem' x _ := one_smul G x
  mul_mem' {g h} hg hh x hx := by rw [mul_smul, hh x hx, hg x hx]
  inv_mem' {g} hg x hx := by
    calc
      g⁻¹ • x = g⁻¹ • (g • x) := by rw [hg x hx]
      _ = (g⁻¹ * g) • x := (mul_smul g⁻¹ g x).symm
      _ = x := by simp

@[simp] theorem mem_erlangenStabilizer_iff (S : Set X) (g : G) :
    g ∈ erlangenStabilizer S ↔ ∀ x ∈ S, g • x = x := Iff.rfl

/-- Fixed-point invariant set `Inv(H)` of a subgroup `H ≤ G`. -/
def erlangenInvariants (H : Subgroup G) : Set X :=
  {x | ∀ h ∈ H, h • x = x}

@[simp] theorem mem_erlangenInvariants_iff (H : Subgroup G) (x : X) :
    x ∈ erlangenInvariants H ↔ ∀ h ∈ H, h • x = x := Iff.rfl

/-- **Erlangen Galois Connection** between subgroups of `G` and subsets of geometric objects `X`. -/
theorem subgroup_le_erlangenStabilizer_iff {H : Subgroup G} {S : Set X} :
    H ≤ erlangenStabilizer S ↔ S ⊆ erlangenInvariants H := by
  constructor
  · intro hS x hx h hh
    exact hS hh x hx
  · intro hH h hh x hx
    exact hH hx h hh

/-- Bundled `GaloisConnection` between subgroups of `G` and dualized invariant sets `(Set X)ᵒᵈ`,
whose associated closure operator is `erlangenClosure`. -/
theorem erlangen_galoisConnection (G X : Type*) [Group G] [MulAction G X] :
    GaloisConnection
      (fun H : Subgroup G => OrderDual.toDual (erlangenInvariants (G := G) (X := X) H))
      (fun S : (Set X)ᵒᵈ => erlangenStabilizer (G := G) (OrderDual.ofDual S)) :=
  fun _ _ => (subgroup_le_erlangenStabilizer_iff (G := G) (X := X)).symm

theorem erlangenStabilizer_antitone {S T : Set X} (hST : S ⊆ T) :
    erlangenStabilizer (G := G) T ≤ erlangenStabilizer (G := G) S :=
  fun _ hg x hx => hg x (hST hx)

theorem erlangenInvariants_antitone {H K : Subgroup G} (hHK : H ≤ K) :
    erlangenInvariants (X := X) K ⊆ erlangenInvariants (X := X) H :=
  fun _ hx h hh => hx h (hHK hh)

/-- The Erlangen symmetry-closure operator `H ↦ Stab_G(Inv_X(H))`. -/
def erlangenClosure (X : Type*) [MulAction G X] (H : Subgroup G) : Subgroup G :=
  erlangenStabilizer (erlangenInvariants (G := G) (X := X) H)

theorem le_erlangenClosure (X : Type*) [MulAction G X] (H : Subgroup G) :
    H ≤ erlangenClosure (G := G) X H :=
  (subgroup_le_erlangenStabilizer_iff (G := G) (X := X)).2 Set.Subset.rfl

theorem erlangenClosure_mono (X : Type*) [MulAction G X] {H K : Subgroup G} (hHK : H ≤ K) :
    erlangenClosure (G := G) X H ≤ erlangenClosure (G := G) X K :=
  erlangenStabilizer_antitone (erlangenInvariants_antitone hHK)

theorem erlangenClosure_idem (X : Type*) [MulAction G X] (H : Subgroup G) :
    erlangenClosure (G := G) X (erlangenClosure (G := G) X H) =
      erlangenClosure (G := G) X H := by
  apply le_antisymm
  · exact erlangenStabilizer_antitone (fun _ hx _ hh => hh _ hx)
  · exact le_erlangenClosure (G := G) X (erlangenClosure (G := G) X H)

/-- If `x` is fixed by every element of `H`, the whole Erlangen closure of `H` fixes `x`. -/
theorem erlangenClosure_le_stabilizer_of_mem {H : Subgroup G} {x : X}
    (hx : x ∈ erlangenInvariants (G := G) H) :
    erlangenClosure (G := G) X H ≤ MulAction.stabilizer G x :=
  fun _ hg => hg x hx

/-- Every point stabilizer is Erlangen-closed. -/
theorem erlangenClosure_stabilizer_eq (x : X) :
    erlangenClosure (G := G) X (MulAction.stabilizer G x) = MulAction.stabilizer G x := by
  apply le_antisymm
  · exact erlangenClosure_le_stabilizer_of_mem (fun _ hh => hh)
  · exact le_erlangenClosure (G := G) X (MulAction.stabilizer G x)

/-- Klein §4 `Abbildung` conjugation transfer for arbitrary stabilizers. -/
theorem erlangen_abbildung_stabilizer_conjugation (g : G) (x : X) :
    MulAction.stabilizer G (g • x) =
      (MulAction.stabilizer G x).map (MulAut.conj g).toMonoidHom := by
  ext h
  simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro hh
    refine ⟨g⁻¹ * h * g, ?_, ?_⟩
    · calc
        (g⁻¹ * h * g) • x = g⁻¹ • (h • (g • x)) := by simp [mul_smul]
        _ = g⁻¹ • (g • x) := by rw [hh]
        _ = x := inv_smul_smul g x
    · change g * (g⁻¹ * h * g) * g⁻¹ = h
      simp [mul_assoc]
  · rintro ⟨k, hk, rfl⟩
    change (g * k * g⁻¹) • (g • x) = g • x
    calc
      (g * k * g⁻¹) • (g • x) = g • (k • (g⁻¹ • (g • x))) := by simp [mul_smul]
      _ = g • (k • x) := by rw [inv_smul_smul]
      _ = g • x := by rw [hk]

end GeneralGalois

section OperatorCompatibility

variable {G A : Type*} [Group G] [Semiring A] [MulSemiringAction G A]

theorem erlangenStabilizer_eq_fixingSubgroup (S : Set A) :
    erlangenStabilizer (G := G) S = fixingSubgroup (G := G) (A := A) S :=
  rfl

theorem erlangenInvariants_eq_fixedPointSet (H : Subgroup G) :
    erlangenInvariants (G := G) (X := A) H = fixedPointSet (G := G) (A := A) H := by
  ext a
  simp [erlangenInvariants, fixedPointSet]

end OperatorCompatibility

section SymmetrySubgroups

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetry subgroup of a vector field `X : E → E` under Fréchet pushforward. -/
def vectorFieldSymmetrySubgroup (X : E → E) : Subgroup (smoothDiffeomorphismSubgroup E) :=
  MulAction.stabilizer (smoothDiffeomorphismSubgroup E) X

/-- Symmetry subgroup (centralizer) of a 1-parameter flow `Φ : Multiplicative ℝ →* G`. -/
def flowSymmetrySubgroup {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Subgroup G :=
  MulAction.stabilizer G Φ

/-- The flow conjugation stabilizer equals `Subgroup.centralizer (Set.range Φ)`. -/
theorem flowSymmetrySubgroup_eq_centralizer {G : Type*} [Group G]
    (Φ : Multiplicative ℝ →* G) :
    flowSymmetrySubgroup Φ = Subgroup.centralizer (Set.range Φ) := by
  ext g
  rw [Subgroup.mem_centralizer_iff, flowSymmetrySubgroup, MulAction.mem_stabilizer_iff,
    DFunLike.ext_iff]
  simp only [flowConjugation_apply]
  constructor
  · intro hg m hm
    rcases hm with ⟨t, rfl⟩
    have hgt : g * Φ t * g⁻¹ = Φ t := hg t
    calc
      Φ t * g = (g * Φ t * g⁻¹) * g := by rw [hgt]
      _ = g * Φ t := by simp [mul_assoc]
  · intro hcomm t
    have ht := hcomm (Φ t) ⟨t, rfl⟩
    calc
      g * Φ t * g⁻¹ = (Φ t * g) * g⁻¹ := by rw [ht]
      _ = Φ t := by simp [mul_assoc]

/-- Any symmetry of a generated flow `Φ` preserves its infinitesimal generator `X` at `t = 0`. -/
theorem flowSymmetrySubgroup_le_vectorFieldSymmetrySubgroup
    (Φ : Multiplicative ℝ →* smoothDiffeomorphismSubgroup E) (X : E → E)
    (hgen : ∀ x : E,
      HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val x) (X x) 0) :
    flowSymmetrySubgroup Φ ≤ vectorFieldSymmetrySubgroup X := by
  intro φ hφ
  change φ • X = X
  funext y
  have h1 : HasDerivAt (fun t : ℝ => ((φ • Φ) (Multiplicative.ofAdd t)).val y) ((φ • X) y) 0 :=
    hasDerivAt_conjFlow_zero φ Φ X y (hgen (φ.val.symm y))
  have hφeq : φ • Φ = Φ := hφ
  rw [hφeq] at h1
  exact h1.unique (hgen y)

/-- **Klein §4 `Abbildung` Symmetry Conjugation** for vector fields:
`Sym(φ · X) = φ Sym(X) φ⁻¹`. -/
theorem klein_abbildung_symmetry_conjugation
    (φ : smoothDiffeomorphismSubgroup E) (X : E → E) :
    vectorFieldSymmetrySubgroup (φ • X) =
      (vectorFieldSymmetrySubgroup X).map (MulAut.conj φ).toMonoidHom :=
  erlangen_abbildung_stabilizer_conjugation φ X

/-- **Klein §4 `Abbildung` Symmetry Conjugation** for 1-parameter flows:
`Sym(g · Φ) = g Sym(Φ) g⁻¹`. -/
theorem klein_abbildung_flow_symmetry_conjugation {G : Type*} [Group G]
    (g : G) (Φ : Multiplicative ℝ →* G) :
    flowSymmetrySubgroup (g • Φ) =
      (flowSymmetrySubgroup Φ).map (MulAut.conj g).toMonoidHom :=
  erlangen_abbildung_stabilizer_conjugation g Φ

/-- Direct invocation of `KleinErlangenProgramGroupsAndProjectiveTransfer.klein_sec4_abbildung_perm_transfer`
for a smooth diffeomorphism `φ : smoothDiffeomorphismSubgroup E`. -/
theorem klein_sec4_diffeo_abbildung_transfer {β : Type*}
    (φ : smoothDiffeomorphismSubgroup E) (H : Subgroup (Equiv.Perm E)) (f : E → β) :
    (∀ g ∈ H, ∀ x : E, f (g x) = f x) ↔
      ∀ g' ∈ Subgroup.map (Equiv.permCongrHom φ.val.toEquiv).toMonoidHom H,
        ∀ y : E, f (φ.val.symm (g' y)) = f (φ.val.symm y) :=
  klein_sec4_abbildung_perm_transfer φ.val.toEquiv H f

end SymmetrySubgroups

section KleinSection2And5Bridges

/-- **Klein §2 Subgroup Adjoining** instantiated on the `SDiff` measure orbit of Lebesgue volume:
invariant readouts on `(Y × orbit Diff(Space) volume)` correspond bijectively to readouts on `Y`
invariant under `SDiff(Space, volume)`. -/
def klein_sec2_sdiff_flow_adjoining_equiv
    {Y β : Type*} [MulAction (smoothDiffeomorphismSubgroup Space) Y] :
    {F : Y × MulAction.orbit (smoothDiffeomorphismSubgroup Space) (volume : Measure Space) → β //
      IsInvariantReadout (smoothDiffeomorphismSubgroup Space)
        (Y × MulAction.orbit (smoothDiffeomorphismSubgroup Space) (volume : Measure Space)) F} ≃
    {f : Y → β //
      IsInvariantReadout
        (MulAction.stabilizer (smoothDiffeomorphismSubgroup Space) (volume : Measure Space)) Y f} :=
  klein_sec2_stabilizer_adjoining_equiv (volume : Measure Space)

/-- **Klein §5 & Fn. 23 Body Faithfulness Kernel**: on the diffeomorphism orbit of a measure `μ`,
the permutation kernel equals the normal core of `SDiff(E, μ)`. -/
theorem klein_sec5_measure_orbit_kernel_eq_normalCore
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) :
    (MulAction.toPermHom (smoothDiffeomorphismSubgroup E)
        (MulAction.orbit (smoothDiffeomorphismSubgroup E) μ)).ker =
      ((smoothVolumePreservingSubgroup μ).comap
        (smoothDiffeomorphismSubgroup E).subtype).normalCore := by
  have h := (klein_sec5_fn23_body_kernel_eq_normalCore
    (G := smoothDiffeomorphismSubgroup E) (X := Measure E) μ).1
  rwa [measure_stabilizer_eq_comap] at h

end KleinSection2And5Bridges

end ErlangenGaloisAndSymmetry

/-! ## 5. Arnold `SDiff` Emergence via Erlangen Symmetry Closure (R3b) -/

section SDiffErlangenClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `SDiff(E, μ)` viewed as a native subgroup of `smoothDiffeomorphismSubgroup E`. -/
abbrev sdiffSubgroup (μ : Measure E) : Subgroup (smoothDiffeomorphismSubgroup E) :=
  (smoothVolumePreservingSubgroup μ).comap (smoothDiffeomorphismSubgroup E).subtype

theorem sdiffSubgroup_eq_measure_stabilizer (μ : Measure E) :
    sdiffSubgroup μ = MulAction.stabilizer (smoothDiffeomorphismSubgroup E) μ :=
  (measure_stabilizer_eq_comap μ).symm

/-- Any family `ℱ` of measure-preserving 1-parameter flows generates a subgroup whose
Erlangen Galois closure on measures is contained in `SDiff(E, μ)`. -/
theorem sdiff_erlangen_closure_of_volume_invariant_flows
    (μ : Measure E) (ℱ : Set (Multiplicative ℝ →* smoothDiffeomorphismSubgroup E))
    (hℱ : ∀ Φ ∈ ℱ, ∀ t : Multiplicative ℝ, Φ t • μ = μ) :
    erlangenClosure (G := smoothDiffeomorphismSubgroup E) (Measure E)
        (Subgroup.closure (⋃ Φ ∈ ℱ, Set.range Φ)) ≤
      sdiffSubgroup μ := by
  have hsub : Subgroup.closure (⋃ Φ ∈ ℱ, Set.range Φ) ≤
      MulAction.stabilizer (smoothDiffeomorphismSubgroup E) μ := by
    rw [Subgroup.closure_le]
    intro φ hφ
    rcases Set.mem_iUnion₂.mp hφ with ⟨Φ, hΦmem, t, rfl⟩
    exact hℱ Φ hΦmem t
  have hclo : erlangenClosure (G := smoothDiffeomorphismSubgroup E) (Measure E)
        (Subgroup.closure (⋃ Φ ∈ ℱ, Set.range Φ)) ≤
      erlangenClosure (G := smoothDiffeomorphismSubgroup E) (Measure E)
        (MulAction.stabilizer (smoothDiffeomorphismSubgroup E) μ) :=
    erlangenClosure_mono (Measure E) hsub
  rw [erlangenClosure_stabilizer_eq, ← sdiffSubgroup_eq_measure_stabilizer] at hclo
  exact hclo

/-- `SDiff(E, μ)` itself is Erlangen-closed with respect to the smooth measure action. -/
theorem erlangenClosure_sdiffSubgroup_eq (μ : Measure E) :
    erlangenClosure (G := smoothDiffeomorphismSubgroup E) (Measure E) (sdiffSubgroup μ) =
      sdiffSubgroup μ := by
  rw [sdiffSubgroup_eq_measure_stabilizer, erlangenClosure_stabilizer_eq]

/-- Instantiation on a single Beltrami flow `ArnoldInformationGeometry.smoothFlowHom s`:
the Erlangen closure of its generated subgroup sits inside `SDiff(Space, volume)`. -/
theorem arnoldBeltrami_sdiff_erlangen_closure (s : ℝ) :
    erlangenClosure (G := smoothDiffeomorphismSubgroup Space) (Measure Space)
        (Subgroup.closure (Set.range (smoothFlowHom s))) ≤
      sdiffSubgroup (volume : Measure Space) := by
  have h := sdiff_erlangen_closure_of_volume_invariant_flows (E := Space)
    (volume : Measure Space) {smoothFlowHom s}
    (fun Φ hΦ t => by
      rcases Set.mem_singleton_iff.mp hΦ with rfl
      exact smoothFlowHom_fixes_volume s t)
  simpa using h

/-- Instantiation on the full Beltrami family `{smoothFlowHom s | s : ℝ}`. -/
theorem arnoldBeltrami_family_sdiff_erlangen_closure :
    erlangenClosure (G := smoothDiffeomorphismSubgroup Space) (Measure Space)
        (Subgroup.closure (⋃ Φ ∈ Set.range smoothFlowHom, Set.range Φ)) ≤
      sdiffSubgroup (volume : Measure Space) :=
  sdiff_erlangen_closure_of_volume_invariant_flows (E := Space)
    (volume : Measure Space) (Set.range smoothFlowHom)
    (fun Φ hΦ t => by
      rcases hΦ with ⟨s, rfl⟩
      exact smoothFlowHom_fixes_volume s t)

end SDiffErlangenClosure

/-! ## 6. Subordination Chain & Homogeneous-Space Orbit Equivalences (R3c) -/

section SubordinationAndQuotients

/-- `Sym_{SDiff}(Φₛ) := Sym_{Diff}(Φₛ) ∩ SDiff(Space, volume)` inside `smoothDiffeomorphismSubgroup Space`. -/
def sdiffFlowSymmetrySubgroup (s : ℝ) : Subgroup (smoothDiffeomorphismSubgroup Space) :=
  flowSymmetrySubgroup (smoothFlowHom s) ⊓ sdiffSubgroup (volume : Measure Space)

/-- `sdiffFlowSymmetrySubgroup s` is the joint stabilizer of `(smoothFlowHom s, volume)`. -/
theorem sdiffFlowSymmetrySubgroup_eq_pair_stabilizer (s : ℝ) :
    sdiffFlowSymmetrySubgroup s =
      MulAction.stabilizer (smoothDiffeomorphismSubgroup Space)
        (smoothFlowHom s, (volume : Measure Space)) := by
  ext φ
  change (φ • smoothFlowHom s = smoothFlowHom s ∧
      φ ∈ sdiffSubgroup (volume : Measure Space)) ↔
    (φ • smoothFlowHom s, φ • (volume : Measure Space)) =
      (smoothFlowHom s, (volume : Measure Space))
  rw [sdiffSubgroup_eq_measure_stabilizer, Prod.ext_iff]
  rfl

/-- Since `Multiplicative ℝ` is abelian, `smoothFlowHom s` lies in its own `SDiff` centralizer. -/
theorem smoothFlowHom_range_le_sdiffFlowSymmetry (s : ℝ) :
    (smoothFlowHom s).range ≤ sdiffFlowSymmetrySubgroup s := by
  rintro φ ⟨t, rfl⟩
  refine ⟨?_, ?_⟩
  · apply DFunLike.ext
    intro r
    change (smoothFlowHom s t • smoothFlowHom s) r = smoothFlowHom s r
    rw [flowConjugation_apply, ← (smoothFlowHom s).map_mul, ← (smoothFlowHom s).map_inv,
      ← (smoothFlowHom s).map_mul]
    congr 1
    simp [mul_assoc]
  · rw [sdiffSubgroup_eq_measure_stabilizer]
    exact smoothFlowHom_mem_stabilizer s t

/-- Subordination `Sym_{SDiff}(Φₛ) ≤ SDiff(Space, volume)`. -/
theorem sdiffFlowSymmetry_le_sdiff (s : ℝ) :
    sdiffFlowSymmetrySubgroup s ≤ sdiffSubgroup (volume : Measure Space) :=
  inf_le_right

/-- Explicit 3-term subordination chain inside `Diff(Space) = smoothDiffeomorphismSubgroup Space`:
`Sym_{SDiff}(Φₛ) ≤ SDiff(Space, volume) ≤ ⊤`. -/
theorem sdiffFlowSymmetry_subordination_chain_diffeo (s : ℝ) :
    sdiffFlowSymmetrySubgroup s ≤ sdiffSubgroup (volume : Measure Space) ∧
      sdiffSubgroup (volume : Measure Space) ≤
        (⊤ : Subgroup (smoothDiffeomorphismSubgroup Space)) :=
  ⟨sdiffFlowSymmetry_le_sdiff s, le_top⟩

/-- Embedding `Sym_{SDiff}(Φₛ)` into `Space ≃ₜ Space` lies inside
`smoothVolumePreservingSubgroup (volume : Measure Space)`. -/
theorem sdiffFlowSymmetry_map_le_smoothVolumePreserving (s : ℝ) :
    (sdiffFlowSymmetrySubgroup s).map (smoothDiffeomorphismSubgroup Space).subtype ≤
      smoothVolumePreservingSubgroup (volume : Measure Space) := by
  rintro _ ⟨φ, hφ, rfl⟩
  exact hφ.2

/-- Explicit 3-term Klein subordination chain inside the single ambient group `Space ≃ₜ Space`:
`Sym_{SDiff}(Φₛ) ≤ SDiff(Space, volume) ≤ Diff(Space)`. -/
theorem arnold_subordination_chain_homeomorph (s : ℝ) :
    (sdiffFlowSymmetrySubgroup s).map (smoothDiffeomorphismSubgroup Space).subtype ≤
        smoothVolumePreservingSubgroup (volume : Measure Space) ∧
      smoothVolumePreservingSubgroup (volume : Measure Space) ≤
        smoothDiffeomorphismSubgroup Space :=
  ⟨sdiffFlowSymmetry_map_le_smoothVolumePreserving s,
    smoothVolumePreserving_le_smooth (volume : Measure Space)⟩

/-- Every volume-preserving flow symmetry also preserves the Beltrami velocity field `velocity s`. -/
theorem sdiffFlowSymmetry_le_velocitySymmetry (s : ℝ) :
    sdiffFlowSymmetrySubgroup s ≤
      vectorFieldSymmetrySubgroup (velocity s) ⊓ sdiffSubgroup (volume : Measure Space) := by
  refine inf_le_inf_right _ ?_
  exact flowSymmetrySubgroup_le_vectorFieldSymmetrySubgroup
    (smoothFlowHom s) (velocity s) (hasDerivAt_smoothFlowHom_zero s)

/-- `𝒪_{Diff}(volume) ≃ Diff(Space) ⧸ SDiff(Space, volume)`. -/
def arnoldMeasureOrbitEquivQuotient :
    MulAction.orbit (smoothDiffeomorphismSubgroup Space) (volume : Measure Space) ≃
      smoothDiffeomorphismSubgroup Space ⧸ sdiffSubgroup (volume : Measure Space) :=
  measureOrbitEquivQuotient (volume : Measure Space)

/-- `𝒪_{Diff}(Φₛ) ≃ Diff(Space) ⧸ Sym_{Diff}(Φₛ)`. -/
def arnoldFlowOrbitEquivQuotient (s : ℝ) :
    MulAction.orbit (smoothDiffeomorphismSubgroup Space) (smoothFlowHom s) ≃
      smoothDiffeomorphismSubgroup Space ⧸ flowSymmetrySubgroup (smoothFlowHom s) :=
  MulAction.orbitEquivQuotientStabilizer (smoothDiffeomorphismSubgroup Space) (smoothFlowHom s)

/-- `𝒪_{SDiff}(Φₛ) ≃ SDiff(Space, volume) ⧸ Stab_{SDiff}(Φₛ)`. -/
def arnoldFlowSDiffOrbitEquivQuotient (s : ℝ) :
    MulAction.orbit (sdiffSubgroup (volume : Measure Space)) (smoothFlowHom s) ≃
      sdiffSubgroup (volume : Measure Space) ⧸
        MulAction.stabilizer (sdiffSubgroup (volume : Measure Space)) (smoothFlowHom s) :=
  MulAction.orbitEquivQuotientStabilizer (sdiffSubgroup (volume : Measure Space)) (smoothFlowHom s)

/-- `𝒪_{Diff}(Φₛ, volume) ≃ Diff(Space) ⧸ Sym_{SDiff}(Φₛ)`. -/
def arnoldFlowMeasurePairOrbitEquivQuotient (s : ℝ) :
    MulAction.orbit (smoothDiffeomorphismSubgroup Space)
        (smoothFlowHom s, (volume : Measure Space)) ≃
      smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s := by
  rw [sdiffFlowSymmetrySubgroup_eq_pair_stabilizer s]
  exact MulAction.orbitEquivQuotientStabilizer (smoothDiffeomorphismSubgroup Space)
    (smoothFlowHom s, (volume : Measure Space))

/-- `𝒪_{Diff}(velocity s) ≃ Diff(Space) ⧸ Sym_{Diff}(velocity s)`. -/
def arnoldVelocityOrbitEquivQuotient (s : ℝ) :
    MulAction.orbit (smoothDiffeomorphismSubgroup Space) (velocity s) ≃
      smoothDiffeomorphismSubgroup Space ⧸ vectorFieldSymmetrySubgroup (velocity s) :=
  MulAction.orbitEquivQuotientStabilizer (smoothDiffeomorphismSubgroup Space) (velocity s)

/-- Canonical equivariant coset projection `G ⧸ H → G ⧸ K` induced by subgroup subordination `H ≤ K`. -/
def quotientProjectionOfLE {G : Type*} [Group G] {H K : Subgroup G} (hHK : H ≤ K) :
    G ⧸ H → G ⧸ K :=
  Quotient.lift (fun g => (QuotientGroup.mk g : G ⧸ K)) fun _ _ h =>
    QuotientGroup.eq.mpr (hHK (QuotientGroup.eq.mp (Quotient.sound h)))

theorem quotientProjectionOfLE_surjective {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) : Function.Surjective (quotientProjectionOfLE hHK) := by
  intro q
  induction q using QuotientGroup.induction_on with
  | H g => exact ⟨(QuotientGroup.mk g : G ⧸ H), rfl⟩

theorem quotientProjectionOfLE_equivariant {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ≤ K) (g : G) (q : G ⧸ H) :
    quotientProjectionOfLE hHK (g • q) = g • quotientProjectionOfLE hHK q := by
  induction q using QuotientGroup.induction_on with
  | H x => rfl

/-- Equivariant coset projection `Diff(Space) ⧸ Sym_{SDiff}(Φₛ) → Diff(Space) ⧸ SDiff(Space, volume)`
witnessing Klein's subordination between the Beltrami-flow geometry and Arnold's incompressible
geometry. -/
def arnoldSubordinationQuotientMap (s : ℝ) :
    smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s →
      smoothDiffeomorphismSubgroup Space ⧸ sdiffSubgroup (volume : Measure Space) :=
  quotientProjectionOfLE (sdiffFlowSymmetry_le_sdiff s)

theorem arnoldSubordinationQuotientMap_surjective (s : ℝ) :
    Function.Surjective (arnoldSubordinationQuotientMap s) :=
  quotientProjectionOfLE_surjective (sdiffFlowSymmetry_le_sdiff s)

theorem arnoldSubordinationQuotientMap_equivariant (s : ℝ)
    (φ : smoothDiffeomorphismSubgroup Space)
    (q : smoothDiffeomorphismSubgroup Space ⧸ sdiffFlowSymmetrySubgroup s) :
    arnoldSubordinationQuotientMap s (φ • q) = φ • arnoldSubordinationQuotientMap s q :=
  quotientProjectionOfLE_equivariant (sdiffFlowSymmetry_le_sdiff s) φ q

end SubordinationAndQuotients

/-! ## 7. Distribution / Foliation Normalizer vs. Pointwise Symmetry (Map 2 Part II) -/

section DistributionNormalizer

section GeneralLinearPushforward

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pushforwardVectorField_zero (φ : smoothDiffeomorphismSubgroup E) :
    pushforwardVectorField φ (0 : E → E) = 0 := by
  funext y
  simp [pushforwardVectorField]

theorem pushforwardVectorField_add (φ : smoothDiffeomorphismSubgroup E) (X Y : E → E) :
    pushforwardVectorField φ (X + Y) = pushforwardVectorField φ X + pushforwardVectorField φ Y := by
  funext y
  simp [pushforwardVectorField]

theorem pushforwardVectorField_smul_real (φ : smoothDiffeomorphismSubgroup E)
    (c : ℝ) (X : E → E) :
    pushforwardVectorField φ (c • X) = c • pushforwardVectorField φ X := by
  funext y
  simp [pushforwardVectorField]

/-- Fréchet pushforward along `φ` as an `ℝ`-linear equivalence on vector fields `E → E`. -/
def pushforwardVectorFieldLinearEquiv (φ : smoothDiffeomorphismSubgroup E) :
    (E → E) ≃ₗ[ℝ] (E → E) where
  toFun := pushforwardVectorField φ
  map_add' := pushforwardVectorField_add φ
  map_smul' := pushforwardVectorField_smul_real φ
  invFun := pushforwardVectorField φ⁻¹
  left_inv X := by
    calc
      pushforwardVectorField φ⁻¹ (pushforwardVectorField φ X) = φ⁻¹ • (φ • X) := rfl
      _ = (φ⁻¹ * φ) • X := (mul_smul φ⁻¹ φ X).symm
      _ = X := by simp
  right_inv X := by
    calc
      pushforwardVectorField φ (pushforwardVectorField φ⁻¹ X) = φ • (φ⁻¹ • X) := rfl
      _ = (φ * φ⁻¹) • X := (mul_smul φ φ⁻¹ X).symm
      _ = X := by simp

@[simp] theorem pushforwardVectorFieldLinearEquiv_apply
    (φ : smoothDiffeomorphismSubgroup E) (X : E → E) :
    pushforwardVectorFieldLinearEquiv φ X = φ • X := rfl

/-- `smoothDiffeomorphismSubgroup E` acts on `ℝ`-submodules (vector-field distributions)
of `E → E` via pushforward image. -/
instance smoothDiffeomorphismSubmoduleAction :
    MulAction (smoothDiffeomorphismSubgroup E) (Submodule ℝ (E → E)) where
  smul φ W := W.map (pushforwardVectorFieldLinearEquiv φ).toLinearMap
  one_smul W := by
    change W.map (pushforwardVectorFieldLinearEquiv (1 : smoothDiffeomorphismSubgroup E)).toLinearMap = W
    ext X
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, pushforwardVectorFieldLinearEquiv_apply,
      one_smul]
    exact ⟨fun ⟨Y, hY, hYX⟩ => hYX ▸ hY, fun hX => ⟨X, hX, rfl⟩⟩
  mul_smul φ ψ W := by
    ext X
    change X ∈ W.map (pushforwardVectorFieldLinearEquiv (φ * ψ)).toLinearMap ↔
      X ∈ (W.map (pushforwardVectorFieldLinearEquiv ψ).toLinearMap).map
        (pushforwardVectorFieldLinearEquiv φ).toLinearMap
    simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      pushforwardVectorFieldLinearEquiv_apply]
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact ⟨ψ • Z, ⟨Z, hZ, rfl⟩, (mul_smul φ ψ Z).symm⟩
    · rintro ⟨Y, ⟨Z, hZ, rfl⟩, rfl⟩
      exact ⟨Z, hZ, mul_smul φ ψ Z⟩

@[simp] theorem smoothDiffeomorphismSubmodule_smul_span
    (φ : smoothDiffeomorphismSubgroup E) (ℱ : Set (E → E)) :
    φ • Submodule.span ℝ ℱ =
      Submodule.span ℝ ((fun X : E → E => φ • X) '' ℱ) := by
  change (Submodule.span ℝ ℱ).map (pushforwardVectorFieldLinearEquiv φ).toLinearMap = _
  rw [Submodule.map_span]
  rfl

/-- Pointwise symmetry subgroup `Sym_G(ℱ) = ⋂ X ∈ ℱ, Sym_G(X)`. -/
def vectorFieldFamilySymmetry (ℱ : Set (E → E)) :
    Subgroup (smoothDiffeomorphismSubgroup E) :=
  erlangenStabilizer ℱ

theorem vectorFieldFamilySymmetry_eq_iInf (ℱ : Set (E → E)) :
    vectorFieldFamilySymmetry ℱ = ⨅ X ∈ ℱ, vectorFieldSymmetrySubgroup X := by
  ext φ
  simp [vectorFieldFamilySymmetry, Subgroup.mem_iInf, vectorFieldSymmetrySubgroup]

/-- Distribution / foliation normalizer `Norm_G(ℱ) = {φ | φ • span ℝ ℱ = span ℝ ℱ}`. -/
def distributionNormalizer (ℱ : Set (E → E)) :
    Subgroup (smoothDiffeomorphismSubgroup E) :=
  MulAction.stabilizer (smoothDiffeomorphismSubgroup E) (Submodule.span ℝ ℱ)

@[simp] theorem mem_distributionNormalizer_iff (ℱ : Set (E → E))
    (φ : smoothDiffeomorphismSubgroup E) :
    φ ∈ distributionNormalizer ℱ ↔
      φ • Submodule.span ℝ ℱ = Submodule.span ℝ ℱ := Iff.rfl

/-- Every pointwise symmetry of `ℱ` normalizes its `ℝ`-linear span. -/
theorem vectorFieldFamilySymmetry_le_distributionNormalizer (ℱ : Set (E → E)) :
    vectorFieldFamilySymmetry ℱ ≤ distributionNormalizer ℱ := by
  intro φ hφ
  rw [mem_distributionNormalizer_iff, smoothDiffeomorphismSubmodule_smul_span]
  have himg : ((fun X : E → E => φ • X) '' ℱ) = ℱ := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      dsimp only
      rwa [hφ Y hY]
    · intro hX
      exact ⟨X, hX, hφ X hX⟩
  rw [himg]

/-- Klein §4 `Abbildung` conjugation for the distribution normalizer. -/
theorem klein_abbildung_distributionNormalizer_conjugation
    (φ : smoothDiffeomorphismSubgroup E) (ℱ : Set (E → E)) :
    distributionNormalizer ((fun X : E → E => φ • X) '' ℱ) =
      (distributionNormalizer ℱ).map (MulAut.conj φ).toMonoidHom := by
  have hact := erlangen_abbildung_stabilizer_conjugation φ (Submodule.span ℝ ℱ)
  rw [smoothDiffeomorphismSubmodule_smul_span] at hact
  exact hact

end GeneralLinearPushforward

section SpatialScalingSeparation

/-- Invertible spatial scaling `x ↦ a • x` on `Space = Fin 3 → ℝ` for `a ≠ 0`. -/
def scaleHomeomorph (a : ℝ) (ha : a ≠ 0) : Space ≃ₜ Space where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv x := by
    ext i
    simp [ha]
  right_inv x := by
    ext i
    simp [ha]
  continuous_toFun := continuous_id.const_smul a
  continuous_invFun := continuous_id.const_smul a⁻¹

/-- Smooth spatial dilation `x ↦ a • x` inside `smoothDiffeomorphismSubgroup Space`. -/
def scaleDiffeo (a : ℝ) (ha : a ≠ 0) : smoothDiffeomorphismSubgroup Space :=
  ⟨scaleHomeomorph a ha,
    contDiff_id.const_smul a,
    contDiff_id.const_smul a⁻¹⟩

@[simp] theorem scaleDiffeo_apply (a : ℝ) (ha : a ≠ 0) (x : Space) :
    (scaleDiffeo a ha).val x = a • x := rfl

@[simp] theorem scaleDiffeo_symm_apply (a : ℝ) (ha : a ≠ 0) (x : Space) :
    (scaleDiffeo a ha).val.symm x = a⁻¹ • x := rfl

theorem scaleDiffeo_fderiv (a : ℝ) (ha : a ≠ 0) (x v : Space) :
    fderiv ℝ ((scaleDiffeo a ha).val : Space → Space) x v = a • v := by
  have h : HasFDerivAt (fun z : Space => a • z) (a • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul a
  have heq : ((scaleDiffeo a ha).val : Space → Space) = fun z : Space => a • z := rfl
  rw [heq, h.fderiv]
  simp

/-- Constant unit vector field along the `x₀` coordinate axis on `Space`. -/
def constE0 : Space → Space := fun _ => ![1, 0, 0]

theorem scaleDiffeo_pushforward_const (a : ℝ) (ha : a ≠ 0) :
    scaleDiffeo a ha • constE0 = a • constE0 := by
  funext y
  rw [pushforwardVectorField_smul_eq, scaleDiffeo_fderiv]
  rfl

/-- Strict separation of distribution normalizers from pointwise symmetries:
spatial dilation by `2` rescales `constE0`, so it normalizes `span ℝ {constE0}` without
lying in `vectorFieldFamilySymmetry {constE0}`. -/
theorem vectorFieldFamilySymmetry_lt_distributionNormalizer_constE0 :
    vectorFieldFamilySymmetry ({constE0} : Set (Space → Space)) <
      distributionNormalizer ({constE0} : Set (Space → Space)) := by
  rw [lt_iff_le_and_ne]
  refine ⟨vectorFieldFamilySymmetry_le_distributionNormalizer _, ?_⟩
  intro heq
  let s2 := scaleDiffeo (2 : ℝ) (by norm_num)
  have hnorm : s2 ∈ distributionNormalizer ({constE0} : Set (Space → Space)) := by
    rw [mem_distributionNormalizer_iff, smoothDiffeomorphismSubmodule_smul_span, Set.image_singleton]
    have hpush : s2 • constE0 = (2 : ℝ) • constE0 :=
      scaleDiffeo_pushforward_const (2 : ℝ) (by norm_num)
    rw [hpush]
    apply le_antisymm
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      exact Submodule.smul_mem _ (2 : ℝ) (Submodule.subset_span (Set.mem_singleton _))
    · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
      have hmem : (2 : ℝ) • constE0 ∈ Submodule.span ℝ {(2 : ℝ) • constE0} :=
        Submodule.subset_span (Set.mem_singleton _)
      have hsmul := Submodule.smul_mem (Submodule.span ℝ {(2 : ℝ) • constE0}) (2⁻¹ : ℝ) hmem
      have hhalf : (2⁻¹ : ℝ) • ((2 : ℝ) • constE0) = constE0 := by
        rw [smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
      rwa [hhalf] at hsmul
  rw [← heq] at hnorm
  have hfix : s2 • constE0 = constE0 := hnorm constE0 (Set.mem_singleton constE0)
  rw [scaleDiffeo_pushforward_const] at hfix
  have h0 := congrFun (congrFun hfix 0) 0
  norm_num [constE0] at h0

end SpatialScalingSeparation

end DistributionNormalizer

/-! ## 8. Alternating `k`-Form Pullback `MulAction`, Contactomorphisms & 4-Step Subordination (Map 3 Part II) -/

section FormActionAndContactSubordination

open InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport
open InfoGeometry.Canonical.ArnoldBeltramiContact
open InfoGeometry.Canonical.ArnoldBeltramiVolumeCharacters
open InfoGeometry.Volume.LogPotential
open InfoGeometry.Quantum.DualFlatKreinGraph

section DifferentialFormsAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pushforward of an alternating `k`-form field along `φ` via pullback by `φ⁻¹`:
`(φ • η)(y) = η(φ⁻¹ y) ∘ D(φ⁻¹)_y`. -/
def pushforwardForm {k : ℕ} (φ : smoothDiffeomorphismSubgroup E)
    (η : E → ContinuousAlternatingMap ℝ E ℝ (Fin k)) :
    E → ContinuousAlternatingMap ℝ E ℝ (Fin k) :=
  fun y => (η (φ.val.symm y)).compContinuousLinearMap
    (fderiv ℝ (φ.val.symm : E → E) y)

/-- `smoothDiffeomorphismSubgroup E` acts on alternating `k`-form fields `E → E [⋀^Fin k]→L[ℝ] ℝ`. -/
instance smoothDiffeomorphismFormAction {k : ℕ} :
    MulAction (smoothDiffeomorphismSubgroup E) (E → ContinuousAlternatingMap ℝ E ℝ (Fin k)) where
  smul := pushforwardForm
  one_smul η := by
    funext y
    ext v
    change (η y) (fun i => fderiv ℝ (id : E → E) y (v i)) = η y v
    simp
  mul_smul φ ψ η := by
    funext y
    ext v
    change (η (ψ.val.symm (φ.val.symm y)))
        (fun i => fderiv ℝ ((ψ.val.symm : E → E) ∘ (φ.val.symm : E → E)) y (v i)) =
      (η (ψ.val.symm (φ.val.symm y)))
        (fun i => fderiv ℝ (ψ.val.symm : E → E) (φ.val.symm y)
          (fderiv ℝ (φ.val.symm : E → E) y (v i)))
    have hψ : DifferentiableAt ℝ (ψ.val.symm : E → E) (φ.val.symm y) :=
      (ψ.property.2.differentiable (by simp)).differentiableAt
    have hφ : DifferentiableAt ℝ (φ.val.symm : E → E) y :=
      (φ.property.2.differentiable (by simp)).differentiableAt
    rw [fderiv_comp y hψ hφ]
    rfl

@[simp] theorem pushforwardForm_smul_eq {k : ℕ} (φ : smoothDiffeomorphismSubgroup E)
    (η : E → ContinuousAlternatingMap ℝ E ℝ (Fin k)) (y : E) :
    (φ • η) y = (η (φ.val.symm y)).compContinuousLinearMap
      (fderiv ℝ (φ.val.symm : E → E) y) := rfl

/-- Symmetry criterion in terms of direct pullback along `φ` at every basepoint `x`. -/
theorem mem_stabilizer_pushforwardForm_iff {k : ℕ}
    (φ : smoothDiffeomorphismSubgroup E) (η : E → ContinuousAlternatingMap ℝ E ℝ (Fin k)) :
    φ ∈ MulAction.stabilizer (smoothDiffeomorphismSubgroup E) η ↔
      ∀ x : E, (η (φ.val x)).compContinuousLinearMap (fderiv ℝ (φ.val : E → E) x) = η x := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hφ x
    have hinv : φ⁻¹ • η = η := by
      calc
        φ⁻¹ • η = φ⁻¹ • (φ • η) := by rw [hφ]
        _ = (φ⁻¹ * φ) • η := (mul_smul φ⁻¹ φ η).symm
        _ = η := by simp
    have hx := congrFun hinv x
    have hsymm_eq : (φ⁻¹).val.symm = φ.val := Homeomorph.symm_symm φ.val
    rw [pushforwardForm_smul_eq, hsymm_eq] at hx
    exact hx
  · intro hpull
    funext y
    ext v
    have hy := congrFun (congrArg DFunLike.coe (hpull (φ.val.symm y)))
      (fun i => fderiv ℝ (φ.val.symm : E → E) y (v i))
    have hφd : DifferentiableAt ℝ (φ.val : E → E) (φ.val.symm y) :=
      (φ.property.1.differentiable (by simp)).differentiableAt
    have hφinvd : DifferentiableAt ℝ (φ.val.symm : E → E) y :=
      (φ.property.2.differentiable (by simp)).differentiableAt
    have hcomp :
        (fderiv ℝ (φ.val : E → E) (φ.val.symm y)).comp (fderiv ℝ (φ.val.symm : E → E) y) =
          ContinuousLinearMap.id ℝ E := by
      rw [← fderiv_comp y hφd hφinvd]
      have hid : ((φ.val : E → E) ∘ (φ.val.symm : E → E)) = fun z => z :=
        funext φ.val.apply_symm_apply
      rw [hid, fderiv_fun_id]
    simp only [pushforwardForm_smul_eq, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      φ.val.apply_symm_apply] at hy ⊢
    have heq :
        ⇑(fderiv ℝ (φ.val : E → E) (φ.val.symm y)) ∘
          (fun i => fderiv ℝ (φ.val.symm : E → E) y (v i)) = v := by
      funext i
      have hci := congrArg (fun f : E →L[ℝ] E => f (v i)) hcomp
      simpa [Function.comp_apply, ContinuousLinearMap.comp_apply] using hci
    rw [heq] at hy
    exact hy.symm

end DifferentialFormsAction

/-- Strict contactomorphism subgroup preserving a 1-form `α` on `Space`. -/
def strictContactSubgroup (α : Space → ContinuousAlternatingMap ℝ Space ℝ (Fin 1)) :
    Subgroup (smoothDiffeomorphismSubgroup Space) :=
  MulAction.stabilizer (smoothDiffeomorphismSubgroup Space) α

/-- Symplectomorphism / 2-form stabilizer subgroup preserving a 2-form `η` on `Space`. -/
def twoFormSymmetrySubgroup (η : Space → ContinuousAlternatingMap ℝ Space ℝ (Fin 2)) :
    Subgroup (smoothDiffeomorphismSubgroup Space) :=
  MulAction.stabilizer (smoothDiffeomorphismSubgroup Space) η

/-- Volume-preserving strict contactomorphism group `Cont(Space, αₛ) ∩ SDiff(Space, volume)`. -/
def sdiffContactSubgroup (s : ℝ) : Subgroup (smoothDiffeomorphismSubgroup Space) :=
  strictContactSubgroup (momentumForm s) ⊓ sdiffSubgroup (volume : Measure Space)

theorem sdiffContactSubgroup_le_sdiff (s : ℝ) :
    sdiffContactSubgroup s ≤ sdiffSubgroup (volume : Measure Space) :=
  inf_le_right

/-- For `s ^ 2 = 1`, the Beltrami flow `smoothFlowHom s` preserves the contact 1-form `momentumForm s`. -/
theorem smoothFlowHom_mem_strictContactSubgroup {s : ℝ} (hs : s ^ 2 = 1)
    (t : Multiplicative ℝ) :
    smoothFlowHom s t ∈ strictContactSubgroup (momentumForm s) := by
  rw [strictContactSubgroup, mem_stabilizer_pushforwardForm_iff]
  intro x
  exact momentumForm_flow_pullback hs t.toAdd x

/-- For `s ^ 2 = 1`, every `smoothFlowHom s t` lies in `Cont(Space, αₛ) ∩ SDiff(Space, volume)`. -/
theorem smoothFlowHom_range_le_sdiffContactSubgroup {s : ℝ} (hs : s ^ 2 = 1) :
    (smoothFlowHom s).range ≤ sdiffContactSubgroup s := by
  rintro _ ⟨t, rfl⟩
  refine ⟨smoothFlowHom_mem_strictContactSubgroup hs t, ?_⟩
  rw [sdiffSubgroup_eq_measure_stabilizer]
  exact smoothFlowHom_mem_stabilizer s t

/-- **4-Step Klein Subordination Chain** for `s ^ 2 = 1`:
`range(Φₛ) ≤ Sym_{SDiff}(Φₛ) ∩ Cont(αₛ) ≤ SDiff ∩ Cont(αₛ) ≤ SDiff ≤ Diff`. -/
theorem arnold_four_step_subordination_chain {s : ℝ} (hs : s ^ 2 = 1) :
    (smoothFlowHom s).range ≤ sdiffFlowSymmetrySubgroup s ⊓ strictContactSubgroup (momentumForm s) ∧
      sdiffFlowSymmetrySubgroup s ⊓ strictContactSubgroup (momentumForm s) ≤
        sdiffContactSubgroup s ∧
      sdiffContactSubgroup s ≤ sdiffSubgroup (volume : Measure Space) ∧
      sdiffSubgroup (volume : Measure Space) ≤
        (⊤ : Subgroup (smoothDiffeomorphismSubgroup Space)) := by
  refine ⟨le_inf (smoothFlowHom_range_le_sdiffFlowSymmetry s)
      (fun _ h => (smoothFlowHom_range_le_sdiffContactSubgroup hs h).1), ?_,
    sdiffContactSubgroup_le_sdiff s, le_top⟩
  intro φ hφ
  exact ⟨hφ.2, hφ.1.2⟩

/-- Ambient subgroup of smooth Euclidean isometries on `Space = Fin 3 → ℝ` (under `coordinateEuclidean`). -/
def euclideanIsometrySubgroup : Subgroup (smoothDiffeomorphismSubgroup Space) where
  carrier := {φ | ∀ x y : Space,
    ‖coordinateEuclidean (φ.val x) - coordinateEuclidean (φ.val y)‖ =
      ‖coordinateEuclidean x - coordinateEuclidean y‖}
  one_mem' x y := rfl
  mul_mem' {φ ψ} hφ hψ x y := by
    calc
      ‖coordinateEuclidean ((φ * ψ).val x) - coordinateEuclidean ((φ * ψ).val y)‖
          = ‖coordinateEuclidean (φ.val (ψ.val x)) - coordinateEuclidean (φ.val (ψ.val y))‖ := rfl
      _ = ‖coordinateEuclidean (ψ.val x) - coordinateEuclidean (ψ.val y)‖ := hφ (ψ.val x) (ψ.val y)
      _ = ‖coordinateEuclidean x - coordinateEuclidean y‖ := hψ x y
  inv_mem' {φ} hφ x y := by
    have h := hφ (φ.val.symm x) (φ.val.symm y)
    rw [φ.val.apply_symm_apply, φ.val.apply_symm_apply] at h
    exact h.symm

/-- `smoothFlowHom 1 1` stretches Euclidean distances cleanly (`(π/2)^2 ≠ 2 + (π/2)^2`),
witnessing that the Beltrami strict contact group is strictly outside `Isom(Space)`. -/
theorem smoothFlowHom_not_mem_euclideanIsometry :
    smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)) ∉ euclideanIsometrySubgroup := by
  intro hiso
  let x₀ : Space := 0
  let y₀ : Space := ![0, 0, Real.pi / 2]
  have h := hiso x₀ y₀
  have hsq :
      ‖coordinateEuclidean ((smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val x₀) -
          coordinateEuclidean ((smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val y₀)‖ ^ 2 =
        ‖coordinateEuclidean x₀ - coordinateEuclidean y₀‖ ^ 2 := by
    rw [h]
  have hfx0 : (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val x₀ = ![1, 0, 0] := by
    change flow 1 1 x₀ = ![1, 0, 0]
    ext i
    fin_cases i <;> simp [flow, x₀, Real.cos_zero, Real.sin_zero]
  have hfy0 :
      (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val y₀ = ![0, -1, Real.pi / 2] := by
    change flow 1 1 y₀ = ![0, -1, Real.pi / 2]
    ext i
    fin_cases i <;> simp [flow, y₀, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hLHS :
      ‖coordinateEuclidean ((smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val x₀) -
          coordinateEuclidean ((smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ))).val y₀)‖ ^ 2 =
        2 + (Real.pi / 2) ^ 2 := by
    rw [hfx0, hfy0, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    ring
  have hRHS :
      ‖coordinateEuclidean x₀ - coordinateEuclidean y₀‖ ^ 2 = (Real.pi / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [x₀, y₀, Fin.sum_univ_three]
  rw [hLHS, hRHS] at hsq
  linarith

/-- Strict non-containment of `sdiffContactSubgroup 1` inside `euclideanIsometrySubgroup`,
paired with the zero log-volume character from `ArnoldBeltramiVolumeCharacters`. -/
theorem not_sdiffContactSubgroup_le_euclideanIsometry :
    ¬ sdiffContactSubgroup 1 ≤ euclideanIsometrySubgroup ∧
      LogAbsVolume (tangentEquiv 1 1 (0 : Space)) = 0 := by
  refine ⟨fun hle => smoothFlowHom_not_mem_euclideanIsometry ?_, tangentEquiv_logAbsVolume 1 1 0⟩
  exact hle (smoothFlowHom_range_le_sdiffContactSubgroup (s := 1) (by norm_num)
    ⟨Multiplicative.ofAdd (1 : ℝ), rfl⟩)

end FormActionAndContactSubordination

/-! ## 9. Scale / Dilaton Short Exact Sequence `SDiff ⊴ Diff_scale ↠ ℝ≥0ˣ` (Map 4) -/

section ScaleDilatonExactSequence

open scoped ENNReal NNReal Matrix
open InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport
open InfoGeometry.Canonical.ArnoldBeltramiVolumeCharacters
open InfoGeometry.Volume.LogPotential
open InfoGeometry.Canonical.LieFlowLogJacobian
open InfoGeometry.Canonical.LieFlowDilatonSymFactorization
open InfoGeometry.Analysis.LieFlowLogJacobianBridge

section GeneralScaleHom

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Non-degeneracy witness for a measure: existence of a measurable set of positive finite measure. -/
def HasFinitePositiveSet (μ : Measure E) : Prop :=
  ∃ s : Set E, MeasurableSet s ∧ μ s ≠ 0 ∧ μ s ≠ ⊤

/-- Constant-scale diffeomorphism subgroup `Diff_{scale}(E, μ) := {φ | ∃ c : ℝ≥0ˣ, φ • μ = c • μ}`. -/
def diffScaleSubgroup (μ : Measure E) : Subgroup (smoothDiffeomorphismSubgroup E) where
  carrier := {φ | ∃ c : ℝ≥0ˣ, φ • μ = (c.val : ℝ≥0∞) • μ}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro φ ψ ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [mul_smul, hd, smoothDiffeomorphism_smul_measure_scale, hc, smul_smul,
      Units.val_mul, ENNReal.coe_mul, mul_comm]
  inv_mem' := by
    rintro φ ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have hact := congrArg (fun ν : Measure E => φ⁻¹ • ν) hc
    rw [inv_smul_smul, smoothDiffeomorphism_smul_measure_scale] at hact
    have hsmul := congrArg (fun ν : Measure E => ((c⁻¹).val : ℝ≥0∞) • ν) hact.symm
    rw [smul_smul] at hsmul
    have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
    rw [hunit, one_smul] at hsmul
    exact hsmul

/-- Alias for `diffScaleSubgroup` preserving Section 9 naming. -/
abbrev measureScaleSubgroup (μ : Measure E) : Subgroup (smoothDiffeomorphismSubgroup E) :=
  diffScaleSubgroup μ

theorem sdiffSubgroup_le_diffScaleSubgroup (μ : Measure E) :
    sdiffSubgroup μ ≤ diffScaleSubgroup μ := by
  intro φ hφ
  refine ⟨1, ?_⟩
  rw [sdiffSubgroup_eq_measure_stabilizer] at hφ
  have hfix : φ • μ = μ := hφ
  simp [hfix]

theorem sdiffSubgroup_le_measureScaleSubgroup (μ : Measure E) :
    sdiffSubgroup μ ≤ measureScaleSubgroup μ :=
  sdiffSubgroup_le_diffScaleSubgroup μ

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- Uniqueness of the constant scale factor given an explicit positive finite-measure witness set `A`. -/
theorem scale_unique_of_witness {μ : Measure E} {A : Set E}
    (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    {c₁ c₂ : ℝ≥0ˣ} (h : (c₁.val : ℝ≥0∞) • μ = (c₂.val : ℝ≥0∞) • μ) : c₁ = c₂ := by
  have hs := congrArg (fun ν : Measure E => ν A) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs
  have heq : (c₁.val : ℝ≥0∞) = (c₂.val : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hA0 hAtop).mp hs
  apply Units.ext
  exact ENNReal.coe_injective heq

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] in
/-- Uniqueness of the constant scale factor whenever `HasFinitePositiveSet μ` holds. -/
theorem scale_unique_of_hasFinitePositiveSet {μ : Measure E} (hμ : HasFinitePositiveSet μ)
    {c₁ c₂ : ℝ≥0ˣ} (h : (c₁.val : ℝ≥0∞) • μ = (c₂.val : ℝ≥0∞) • μ) : c₁ = c₂ := by
  rcases hμ with ⟨s, _, hs0, hstop⟩
  have hs := congrArg (fun ν : Measure E => ν s) h
  simp only [Measure.smul_apply, smul_eq_mul] at hs
  have heq : (c₁.val : ℝ≥0∞) = (c₂.val : ℝ≥0∞) :=
    (ENNReal.mul_left_inj hs0 hstop).mp hs
  apply Units.ext
  exact ENNReal.coe_injective heq

/-- Constructive dilaton character `χ_dil : Diff_{scale}(E, μ) →* ℝ≥0ˣ` defined without
`Classical.choose` via the ratio `((φ • μ) A / μ A).toNNReal` on a positive finite-measure set `A`. -/
def chiDil (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    diffScaleSubgroup μ →* ℝ≥0ˣ where
  toFun φ := Units.mk0 (((φ.1 • μ) A / μ A).toNNReal) (by
    obtain ⟨c, hc⟩ := φ.property
    have hval : ((φ.1 • μ) A / μ A) = (c.val : ℝ≥0∞) := by
      rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    rw [hval, ENNReal.toNNReal_coe]
    exact c.ne_zero)
  map_one' := by
    apply Units.ext
    change (((1 : smoothDiffeomorphismSubgroup E) • μ) A / μ A).toNNReal = 1
    rw [one_smul, ENNReal.div_self hA0 hAtop, ENNReal.toNNReal_one]
  map_mul' φ ψ := by
    obtain ⟨c, hc⟩ := φ.property
    obtain ⟨d, hd⟩ := ψ.property
    have hmul : ((φ * ψ).1 • μ) = ((c * d).val : ℝ≥0∞) • μ := by
      change (φ.1 * ψ.1) • μ = _
      rw [mul_smul, hd, smoothDiffeomorphism_smul_measure_scale, hc, smul_smul,
        Units.val_mul, ENNReal.coe_mul, mul_comm]
    apply Units.ext
    change (((φ * ψ).1 • μ) A / μ A).toNNReal =
      (((φ.1 • μ) A / μ A).toNNReal) * (((ψ.1 • μ) A / μ A).toNNReal)
    have h1 : ((φ * ψ).1 • μ) A / μ A = ((c * d).val : ℝ≥0∞) := by
      rw [hmul, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    have h2 : (φ.1 • μ) A / μ A = (c.val : ℝ≥0∞) := by
      rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    have h3 : (ψ.1 • μ) A / μ A = (d.val : ℝ≥0∞) := by
      rw [hd, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop]
    rw [h1, h2, h3, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe, ENNReal.toNNReal_coe,
      Units.val_mul]

/-- Exact evaluation of `chiDil` on any element scaling `μ` by `c`. -/
theorem chiDil_apply_eq_scale (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    {φ : diffScaleSubgroup μ} {c : ℝ≥0ˣ} (hc : φ.1 • μ = (c.val : ℝ≥0∞) • μ) :
    chiDil μ A hA0 hAtop φ = c := by
  apply Units.ext
  change ((φ.1 • μ) A / μ A).toNNReal = c.val
  rw [hc, Measure.smul_apply, smul_eq_mul, ENNReal.mul_div_cancel_right hA0 hAtop,
    ENNReal.toNNReal_coe]

@[simp] theorem chiDil_spec (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    (φ : diffScaleSubgroup μ) :
    φ.1 • μ = ((chiDil μ A hA0 hAtop φ).val : ℝ≥0∞) • μ := by
  obtain ⟨c, hc⟩ := φ.property
  rw [chiDil_apply_eq_scale μ A hA0 hAtop hc]
  exact hc

theorem chiDil_eq_iff (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤)
    (φ : diffScaleSubgroup μ) (c : ℝ≥0ˣ) :
    chiDil μ A hA0 hAtop φ = c ↔ φ.1 • μ = (c.val : ℝ≥0∞) • μ := by
  constructor
  · intro h
    rw [← h]
    exact chiDil_spec μ A hA0 hAtop φ
  · exact chiDil_apply_eq_scale μ A hA0 hAtop

/-- Kernel of `chiDil` is precisely `SDiff(E, μ)` inside `Diff_{scale}(E, μ)`. -/
theorem chiDil_ker_eq_sdiffSubgroup (μ : Measure E) (A : Set E) (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    (chiDil μ A hA0 hAtop).ker = (sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ) := by
  ext φ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sdiffSubgroup_eq_measure_stabilizer,
    MulAction.mem_stabilizer_iff, chiDil_eq_iff]
  simp

/-- `SDiff(E, μ)` is unconditionally a normal subgroup of `Diff_{scale}(E, μ)` (`SDiff ⊴ Diff_{scale}`),
proved directly without needing any finite-positive-set witness. -/
instance sdiff_normal_in_diffScaleSubgroup (μ : Measure E) :
    ((sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf, sdiffSubgroup_eq_measure_stabilizer,
      MulAction.mem_stabilizer_iff] at hn ⊢
    obtain ⟨c, hc⟩ := g.property
    have hginv : g.1⁻¹ • μ = ((c⁻¹).val : ℝ≥0∞) • μ := by
      have hact := congrArg (fun ν : Measure E => g.1⁻¹ • ν) hc
      rw [inv_smul_smul, smoothDiffeomorphism_smul_measure_scale] at hact
      have hsmul := congrArg (fun ν : Measure E => ((c⁻¹).val : ℝ≥0∞) • ν) hact.symm
      rw [smul_smul] at hsmul
      have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
        exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
      rw [hunit, one_smul] at hsmul
      exact hsmul
    change (g.1 * n.1 * g.1⁻¹) • μ = μ
    rw [mul_assoc, mul_smul, mul_smul, hginv, smoothDiffeomorphism_smul_measure_scale, hn,
      smoothDiffeomorphism_smul_measure_scale, hc, smul_smul]
    have hunit : (((c⁻¹).val : ℝ≥0∞) * (c.val : ℝ≥0∞)) = 1 := by
      exact_mod_cast (inv_mul_cancel₀ c.ne_zero : (c⁻¹ : ℝ≥0) * (c : ℝ≥0) = 1)
    rw [hunit, one_smul]

/-- First Isomorphism Theorem for the dilaton subordination sequence:
`Diff_{scale}(E, μ) ⧸ SDiff(E, μ) ≃* (chiDil μ A hA0 hAtop).range`. -/
def diffScale_quotient_sdiff_equiv_range (μ : Measure E) (A : Set E)
    (hA0 : μ A ≠ 0) (hAtop : μ A ≠ ⊤) :
    diffScaleSubgroup μ ⧸ (sdiffSubgroup μ).subgroupOf (diffScaleSubgroup μ) ≃*
      (chiDil μ A hA0 hAtop).range :=
  (QuotientGroup.quotientMulEquivOfEq (chiDil_ker_eq_sdiffSubgroup μ A hA0 hAtop).symm).trans
    (QuotientGroup.quotientKerEquivRange (chiDil μ A hA0 hAtop))

/-- **Finite-Measure Collapse**: on any nonzero finite measure (`[IsFiniteMeasure μ]`, `μ ≠ 0`),
every constant-scale diffeomorphism preserves `μ` (`Diff_{scale}(E, μ) = SDiff(E, μ)`). -/
theorem diffScaleSubgroup_eq_sdiff_of_isFiniteMeasure (μ : Measure E) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    diffScaleSubgroup μ = sdiffSubgroup μ := by
  apply le_antisymm _ (sdiffSubgroup_le_diffScaleSubgroup μ)
  intro φ hφ
  obtain ⟨c, hc⟩ := hφ
  have horb : (c.val : ℝ≥0∞) • μ ∈ MulAction.orbit (smoothDiffeomorphismSubgroup E) μ :=
    ⟨φ, hc⟩
  have hc1 : (c.val : ℝ≥0∞) = 1 := scale_eq_one_of_mem_measureOrbit μ hμ (c.val : ℝ≥0∞) horb
  rw [sdiffSubgroup_eq_measure_stabilizer, MulAction.mem_stabilizer_iff, hc, hc1, one_smul]

end GeneralScaleHom

/-- Unit cube `[0, 1]^3` in `Space = Fin 3 → ℝ`. -/
def unitCube : Set Space := Set.Icc (0 : Space) (fun _ => 1)

theorem volume_unitCube_eq_one : (volume : Measure Space) unitCube = 1 := by
  have hpi : unitCube = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp [unitCube, Set.mem_Icc, Pi.le_def]
  rw [hpi, MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

theorem volume_unitCube_ne_zero : (volume : Measure Space) unitCube ≠ 0 := by
  rw [volume_unitCube_eq_one]
  exact one_ne_zero

theorem volume_unitCube_ne_top : (volume : Measure Space) unitCube ≠ ⊤ := by
  rw [volume_unitCube_eq_one]
  exact ENNReal.one_ne_top

/-- Unit cube `[0, 1]^3` witnesses `HasFinitePositiveSet` for Lebesgue volume on `Space = Fin 3 → ℝ`. -/
theorem volume_hasFinitePositiveSet : HasFinitePositiveSet (volume : Measure Space) :=
  ⟨unitCube, measurableSet_Icc, volume_unitCube_ne_zero, volume_unitCube_ne_top⟩

/-- Explicit spatial homothety `dilationDiffeo r hr : smoothDiffeomorphismSubgroup Space` (`x ↦ r • x`)
for positive `r : ℝ`. -/
def dilationDiffeo (r : ℝ) (hr : 0 < r) : smoothDiffeomorphismSubgroup Space :=
  scaleDiffeo r hr.ne'

@[simp] theorem dilationDiffeo_apply (r : ℝ) (hr : 0 < r) (x : Space) :
    (dilationDiffeo r hr).val x = r • x := rfl

theorem dilationDiffeo_fderiv (r : ℝ) (hr : 0 < r) (x : Space) :
    fderiv ℝ ((dilationDiffeo r hr).val : Space → Space) x =
      r • ContinuousLinearMap.id ℝ Space := by
  have h : HasFDerivAt (fun z : Space => r • z) (r • ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).const_smul r
  have heq : ((dilationDiffeo r hr).val : Space → Space) = fun z : Space => r • z := rfl
  rw [heq, h.fderiv]

/-- The Jacobian determinant of `dilationDiffeo r hr` at every point `x : Space` is `r ^ 3`. -/
theorem dilationDiffeo_jacobian_det (r : ℝ) (hr : 0 < r) (x : Space) :
    LinearMap.det (fderiv ℝ ((dilationDiffeo r hr).val : Space → Space) x).toLinearMap =
      r ^ 3 := by
  rw [dilationDiffeo_fderiv r hr x]
  change LinearMap.det (r • LinearMap.id (R := ℝ) (M := Space)) = r ^ 3
  rw [LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun]

/-- Exact action of spatial scaling `scaleDiffeo a ha` on Lebesgue volume of `Space = Fin 3 → ℝ`. -/
theorem scaleDiffeo_smul_volume (a : ℝ) (ha : a ≠ 0) :
    scaleDiffeo a ha • (volume : Measure Space) = ENNReal.ofReal |(a ^ 3)⁻¹| • volume := by
  have hmap :
      scaleDiffeo a ha • (volume : Measure Space) =
        Measure.map (fun x : Space => a • x) (volume : Measure Space) := rfl
  rw [hmap, Measure.map_addHaar_smul (volume : Measure Space) ha, Module.finrank_fin_fun]

/-- Measure action of positive spatial homothety `dilationDiffeo r hr` on Lebesgue `volume`:
`(dilationDiffeo r hr) • volume = (Real.toNNReal (r⁻¹ ^ 3) : ℝ≥0∞) • volume`. -/
theorem dilationDiffeo_smul_volume (r : ℝ) (hr : 0 < r) :
    dilationDiffeo r hr • (volume : Measure Space) =
      ((Real.toNNReal (r⁻¹ ^ 3) : ℝ≥0) : ℝ≥0∞) • volume := by
  rw [dilationDiffeo, scaleDiffeo_smul_volume r hr.ne']
  have hinvpos : 0 ≤ (r ^ 3)⁻¹ := (inv_pos.mpr (pow_pos hr 3)).le
  rw [abs_of_nonneg hinvpos, inv_pow, ENNReal.ofReal]

/-- `scaleDiffeo a ha` lies in `diffScaleSubgroup volume` for every `a ≠ 0`. -/
theorem scaleDiffeo_mem_diffScaleSubgroup (a : ℝ) (ha : a ≠ 0) :
    scaleDiffeo a ha ∈ diffScaleSubgroup (volume : Measure Space) := by
  have hpos : 0 < |(a ^ 3)⁻¹| := abs_pos.mpr (inv_ne_zero (pow_ne_zero 3 ha))
  let r0 : ℝ≥0 := ⟨|(a ^ 3)⁻¹|, hpos.le⟩
  let c : ℝ≥0ˣ := Units.mk0 r0 (NNReal.coe_ne_zero.mp hpos.ne')
  refine ⟨c, ?_⟩
  rw [scaleDiffeo_smul_volume a ha]
  congr 1
  exact ENNReal.ofReal_eq_coe_nnreal hpos.le

theorem dilationDiffeo_mem_diffScaleSubgroup (r : ℝ) (hr : 0 < r) :
    dilationDiffeo r hr ∈ diffScaleSubgroup (volume : Measure Space) :=
  scaleDiffeo_mem_diffScaleSubgroup r hr.ne'

/-- Constructive dilaton character on `(Space, volume)` instantiated at `unitCube = [0, 1]^3`. -/
def chiDilVolume : diffScaleSubgroup (volume : Measure Space) →* ℝ≥0ˣ :=
  chiDil (volume : Measure Space) unitCube volume_unitCube_ne_zero volume_unitCube_ne_top

/-- Exact evaluation of `chiDilVolume` on `dilationDiffeo r hr`: `r⁻¹ ^ 3`. -/
theorem chiDilVolume_dilationDiffeo (r : ℝ) (hr : 0 < r) :
    (chiDilVolume ⟨dilationDiffeo r hr, dilationDiffeo_mem_diffScaleSubgroup r hr⟩).val =
      Real.toNNReal (r⁻¹ ^ 3) := by
  have hpos : 0 < r⁻¹ ^ 3 := pow_pos (inv_pos.mpr hr) 3
  let c : ℝ≥0ˣ := Units.mk0 (Real.toNNReal (r⁻¹ ^ 3))
    (ne_of_gt (Real.toNNReal_pos.mpr hpos))
  let d : diffScaleSubgroup (volume : Measure Space) :=
    ⟨dilationDiffeo r hr, dilationDiffeo_mem_diffScaleSubgroup r hr⟩
  have hc : d.1 • (volume : Measure Space) = (c.val : ℝ≥0∞) • volume :=
    dilationDiffeo_smul_volume r hr
  have heq := chiDil_apply_eq_scale (volume : Measure Space) unitCube
    volume_unitCube_ne_zero volume_unitCube_ne_top hc
  exact congrArg Units.val heq

/-- Surjectivity of `chiDilVolume : Diff_{scale}(Space, volume) →* ℝ≥0ˣ`. -/
theorem chiDilVolume_surjective : Function.Surjective chiDilVolume := by
  intro r
  have hrpos : 0 < (r.val : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr r.ne_zero)
  let a : ℝ := (r.val : ℝ) ^ (-(1 / 3 : ℝ))
  have hapos : 0 < a := Real.rpow_pos_of_pos hrpos _
  refine ⟨⟨dilationDiffeo a hapos, dilationDiffeo_mem_diffScaleSubgroup a hapos⟩, ?_⟩
  rw [chiDilVolume, chiDil_eq_iff]
  change dilationDiffeo a hapos • (volume : Measure Space) = (r.val : ℝ≥0∞) • volume
  rw [dilationDiffeo, scaleDiffeo_smul_volume a hapos.ne']
  have ha3 : a ^ 3 = (r.val : ℝ)⁻¹ := by
    dsimp [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le]
    norm_num
    exact Real.rpow_neg_one (r.val : ℝ)
  have hinv : |(a ^ 3)⁻¹| = (r.val : ℝ) := by
    rw [ha3, inv_inv, abs_of_pos hrpos]
  rw [hinv, ENNReal.ofReal_coe_nnreal]

/-- **Strict Subordination `SDiff(Space, volume) < Diff_{scale}(Space, volume)`**:
unlike finite-measure spaces, Lebesgue `volume` on `Space` admits nontrivial dilations (`dilationDiffeo 2`),
making `chiDilVolume` nontrivial (`(chiDilVolume ...).val = 1/8 ≠ 1`). -/
theorem sdiffSubgroup_lt_diffScaleSubgroup_volume :
    sdiffSubgroup (volume : Measure Space) < diffScaleSubgroup (volume : Measure Space) := by
  rw [lt_iff_le_and_ne]
  refine ⟨sdiffSubgroup_le_diffScaleSubgroup _, ?_⟩
  intro heq
  let d2 : diffScaleSubgroup (volume : Measure Space) :=
    ⟨dilationDiffeo 2 (by norm_num), dilationDiffeo_mem_diffScaleSubgroup 2 (by norm_num)⟩
  have hd2_sdiff : d2.1 ∈ sdiffSubgroup (volume : Measure Space) := by
    rw [heq]
    exact d2.2
  have hker : d2 ∈ chiDilVolume.ker := by
    rw [chiDilVolume, chiDil_ker_eq_sdiffSubgroup]
    exact hd2_sdiff
  have hval := congrArg Units.val (MonoidHom.mem_ker.mp hker)
  rw [chiDilVolume_dilationDiffeo 2 (by norm_num)] at hval
  have hreal := congrArg (fun x : ℝ≥0 => (x : ℝ)) hval
  rw [Real.coe_toNNReal _ (by norm_num)] at hreal
  norm_num at hreal

/-- First Isomorphism Theorem for the scale exact sequence:
`Diff_{scale}(Space, volume) ⧸ SDiff(Space, volume) ≃* ℝ≥0ˣ`. -/
def measureScale_quotient_sdiff_equiv :
    diffScaleSubgroup (volume : Measure Space) ⧸
        (sdiffSubgroup (volume : Measure Space)).subgroupOf
          (diffScaleSubgroup (volume : Measure Space)) ≃* ℝ≥0ˣ :=
  (QuotientGroup.quotientMulEquivOfEq
      (chiDil_ker_eq_sdiffSubgroup (volume : Measure Space) unitCube
        volume_unitCube_ne_zero volume_unitCube_ne_top).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective chiDilVolume chiDilVolume_surjective)

/-- Exact bridge from spatial scaling to `LieFlowLogJacobian` and `LieFlowDilatonSymFactorization`:
uniform scaling `dilationDiffeo a ha` (`a > 0`) carries log-Jacobian `-3 log a`, contrasting
with zero log-volume on `tangentEquiv` and skew Killing generators. -/
theorem scaleDiffeo_logJacobian_eq (a : ℝ) (ha : 0 < a) (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hskew : Aᵀ = -A) (s t : ℝ) (x : Space) :
    logJacobianCocycle
        (LinearMap.det (fderiv ℝ ((dilationDiffeo a ha).val : Space → Space) x).toLinearMap) =
      -3 * Real.log a ∧
      LogAbsVolume (tangentEquiv s t x) = 0 ∧
      lieFlowLogJacobian A t = 0 := by
  refine ⟨?_, tangentEquiv_logAbsVolume s t x, lieFlowLogJacobian_eq_zero_of_skew A hskew t⟩
  rw [dilationDiffeo_jacobian_det a ha x]
  dsimp [logJacobianCocycle]
  rw [Real.log_pow, Nat.cast_ofNat, neg_mul]

end ScaleDilatonExactSequence

/-! ## 10. Infinitesimal Lie Brackets, Pushforward Naturality, & Klein Fn. 8 Irreversibility (Map 5) -/

section InfinitesimalBracketAndKleinFn8

section GeneralVectorFieldBracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Geometric vector-field commutator `[X, Y](x) := DY_x(X x) - DX_x(Y x)`. -/
def vectorFieldBracket (X Y : E → E) : E → E :=
  fun x => fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x)

theorem vectorFieldBracket_self (X : E → E) :
    vectorFieldBracket X X = 0 := by
  funext x
  simp [vectorFieldBracket]

theorem vectorFieldBracket_antisymm (X Y : E → E) :
    vectorFieldBracket X Y = -vectorFieldBracket Y X := by
  funext x
  simp [vectorFieldBracket, neg_sub]

theorem vectorFieldBracket_add_left (X₁ X₂ Y : E → E)
    (hX₁ : Differentiable ℝ X₁) (hX₂ : Differentiable ℝ X₂) :
    vectorFieldBracket (X₁ + X₂) Y = vectorFieldBracket X₁ Y + vectorFieldBracket X₂ Y := by
  funext x
  have hsum : fderiv ℝ (X₁ + X₂) x = fderiv ℝ X₁ x + fderiv ℝ X₂ x :=
    fderiv_add (hX₁ x) (hX₂ x)
  simp only [vectorFieldBracket, Pi.add_apply, hsum, add_apply, map_add]
  abel

theorem vectorFieldBracket_smul_left (c : ℝ) (X Y : E → E) (hX : Differentiable ℝ X) :
    vectorFieldBracket (c • X) Y = c • vectorFieldBracket X Y := by
  funext x
  have hsmul : fderiv ℝ (c • X) x = c • fderiv ℝ X x :=
    fderiv_const_smul (hX x) c
  simp only [vectorFieldBracket, Pi.smul_apply, hsmul, smul_apply,
    map_smul, smul_sub]

/-- Submodule of `C^∞` smooth vector fields on `E`. -/
def smoothVectorFieldSubmodule (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Submodule ℝ (E → E) where
  carrier := {X | ContDiff ℝ ∞ X}
  zero_mem' := show ContDiff ℝ ∞ (0 : E → E) from contDiff_const
  add_mem' {X Y} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :=
    show ContDiff ℝ ∞ (X + Y) from ContDiff.add hX hY
  smul_mem' c X (hX : ContDiff ℝ ∞ X) :=
    show ContDiff ℝ ∞ (c • X) from contDiff_const.smul hX

/-- Infinitesimal symmetry Lie centralizer `sym(X) = ker(ad_X)` on smooth vector fields. -/
def infinitesimalSymmetrySubmodule (X : smoothVectorFieldSubmodule E) :
    Submodule ℝ (smoothVectorFieldSubmodule E) where
  carrier := {Y | vectorFieldBracket Y.1 X.1 = 0}
  zero_mem' := by
    funext x
    simp [vectorFieldBracket]
  add_mem' {Y₁ Y₂} h₁ h₂ := by
    have hY₁ : ContDiff ℝ ∞ Y₁.1 := by simpa [smoothVectorFieldSubmodule] using Y₁.property
    have hY₂ : ContDiff ℝ ∞ Y₂.1 := by simpa [smoothVectorFieldSubmodule] using Y₂.property
    have hdiff₁ : Differentiable ℝ Y₁.1 := hY₁.differentiable (by simp)
    have hdiff₂ : Differentiable ℝ Y₂.1 := hY₂.differentiable (by simp)
    change vectorFieldBracket (Y₁.1 + Y₂.1) X.1 = 0
    rw [vectorFieldBracket_add_left Y₁.1 Y₂.1 X.1 hdiff₁ hdiff₂, h₁, h₂, add_zero]
  smul_mem' c {Y} hY := by
    have hYc : ContDiff ℝ ∞ Y.1 := by simpa [smoothVectorFieldSubmodule] using Y.property
    have hdiff : Differentiable ℝ Y.1 := hYc.differentiable (by simp)
    change vectorFieldBracket (c • Y.1) X.1 = 0
    rw [vectorFieldBracket_smul_left c Y.1 X.1 hdiff, hY, smul_zero]

private theorem fderiv_diffeo_pushforward_apply
    (φ : smoothDiffeomorphismSubgroup E) (X Y : E → E)
    (hY : ContDiff ℝ ∞ Y) (x : E) :
    fderiv ℝ (φ • Y) (φ.val x) ((φ • X) (φ.val x)) =
      fderiv ℝ (φ.val : E → E) x (fderiv ℝ Y x (X x)) +
        fderiv ℝ (fderiv ℝ (φ.val : E → E)) x (X x) (Y x) := by
  let z₀ : E := φ.val x
  have hφ_at : HasFDerivAt (φ.val : E → E) (fderiv ℝ (φ.val : E → E) x) x :=
    (φ.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hφinv_at :
      HasFDerivAt (φ.val.symm : E → E) (fderiv ℝ (φ.val.symm : E → E) z₀) z₀ :=
    (φ.property.2.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hφ_fderiv_diff :
      HasFDerivAt (fderiv ℝ (φ.val : E → E))
        (fderiv ℝ (fderiv ℝ (φ.val : E → E)) x) (φ.val.symm z₀) := by
    rw [show φ.val.symm z₀ = x from φ.val.symm_apply_apply x]
    exact ((φ.property.1.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hY_at : HasFDerivAt Y (fderiv ℝ Y x) (φ.val.symm z₀) := by
    rw [show φ.val.symm z₀ = x from φ.val.symm_apply_apply x]
    exact (hY.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hg1 :
      HasFDerivAt (fun z => fderiv ℝ (φ.val : E → E) (φ.val.symm z))
        ((fderiv ℝ (fderiv ℝ (φ.val : E → E)) x).comp
          (fderiv ℝ (φ.val.symm : E → E) z₀)) z₀ :=
    hφ_fderiv_diff.comp z₀ hφinv_at
  have hg2 :
      HasFDerivAt (fun z => Y (φ.val.symm z))
        ((fderiv ℝ Y x).comp (fderiv ℝ (φ.val.symm : E → E) z₀)) z₀ :=
    hY_at.comp z₀ hφinv_at
  have hpush0 := hg1.clm_apply hg2
  rw [φ.val.symm_apply_apply x] at hpush0
  have hpush :
      HasFDerivAt (φ • Y)
        ((fderiv ℝ (φ.val : E → E) x).comp ((fderiv ℝ Y x).comp (fderiv ℝ (φ.val.symm : E → E) z₀)) +
          ((fderiv ℝ (fderiv ℝ (φ.val : E → E)) x).comp
            (fderiv ℝ (φ.val.symm : E → E) z₀)).flip (Y x)) z₀ := hpush0
  have hBA :
      fderiv ℝ (φ.val.symm : E → E) z₀ (fderiv ℝ (φ.val : E → E) x (X x)) = X x := by
    have hcomp := (hφinv_at.comp x hφ_at).fderiv
    have hid : ((φ.val.symm : E → E) ∘ (φ.val : E → E)) = fun z => z :=
      funext φ.val.symm_apply_apply
    have hcomp' :
        fderiv ℝ ((φ.val.symm : E → E) ∘ (φ.val : E → E)) x =
          (fderiv ℝ (φ.val.symm : E → E) z₀).comp (fderiv ℝ (φ.val : E → E) x) := hcomp
    rw [hid, fderiv_fun_id] at hcomp'
    have hci := congrArg (fun f : E →L[ℝ] E => f (X x)) hcomp'
    simpa [z₀, ContinuousLinearMap.comp_apply] using hci.symm
  rw [pushforwardVectorField_apply_map, hpush.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, hBA]

/-- **Naturality of the Lie Bracket under Smooth Pushforward**:
for any smooth diffeomorphism `φ` and smooth vector fields `X, Y`,
`φ • [X, Y] = [φ • X, φ • Y]`, proved via second-derivative symmetry
(`ContDiffAt.isSymmSndFDerivAt`). -/
theorem pushforward_vectorFieldBracket
    (φ : smoothDiffeomorphismSubgroup E) (X Y : smoothVectorFieldSubmodule E) :
    φ • vectorFieldBracket X.1 Y.1 = vectorFieldBracket (φ • X.1) (φ • Y.1) := by
  funext y
  have hX : ContDiff ℝ ∞ X.1 := by simpa [smoothVectorFieldSubmodule] using X.property
  have hY : ContDiff ℝ ∞ Y.1 := by simpa [smoothVectorFieldSubmodule] using Y.property
  rw [← φ.val.apply_symm_apply y]
  let x := φ.val.symm y
  rw [pushforwardVectorField_apply_map]
  simp only [vectorFieldBracket]
  rw [fderiv_diffeo_pushforward_apply φ X.1 Y.1 hY x,
      fderiv_diffeo_pushforward_apply φ Y.1 X.1 hX x]
  have hsymm :
      fderiv ℝ (fderiv ℝ (φ.val : E → E)) x (X.1 x) (Y.1 x) =
        fderiv ℝ (fderiv ℝ (φ.val : E → E)) x (Y.1 x) (X.1 x) :=
    ((φ.property.1.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (X.1 x) (Y.1 x)
  rw [hsymm, map_sub]
  abel

end GeneralVectorFieldBracket

section ConcreteBracketTower

/-- Raising shear generator `x₁ ∂₀` on `Space = Fin 3 → ℝ`. -/
def shearXYField : Space → Space := fun x => ![x 1, 0, 0]

/-- Lowering shear generator `x₀ ∂₁` on `Space = Fin 3 → ℝ`. -/
def shearYXField : Space → Space := fun x => ![0, x 0, 0]

/-- Cartan shear commutator `x₁ ∂₁ - x₀ ∂₀` on `Space = Fin 3 → ℝ`. -/
def cartanShearField : Space → Space := fun x => ![-x 0, x 1, 0]

private theorem fderiv_linear_space (L : Space →L[ℝ] Space) (x v : Space) :
    fderiv ℝ L x v = L v := by
  rw [L.hasFDerivAt.fderiv]

/-- Continuous linear map underlying `shearXYField`. -/
def shearXYCLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 1 : Space →L[ℝ] ℝ).smulRight ![1, 0, 0]

/-- Continuous linear map underlying `shearYXField`. -/
def shearYXCLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 0 : Space →L[ℝ] ℝ).smulRight ![0, 1, 0]

/-- Continuous linear map underlying `cartanShearField`. -/
def cartanShearCLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 1 : Space →L[ℝ] ℝ).smulRight ![0, 1, 0] -
    (ContinuousLinearMap.proj 0 : Space →L[ℝ] ℝ).smulRight ![1, 0, 0]

theorem shearXYField_eq_clm : shearXYField = (shearXYCLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [shearXYField, shearXYCLM]

theorem shearYXField_eq_clm : shearYXField = (shearYXCLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [shearYXField, shearYXCLM]

theorem cartanShearField_eq_clm : cartanShearField = (cartanShearCLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [cartanShearField, cartanShearCLM]

/-- **Noncommutativity Obstruction on `Space` (`sl₂(ℝ)` Algebra)**:
`[shearXY, shearYX] = cartanShear ≠ 0`, `[cartanShear, shearXY] = 2 • shearXY`,
and `[cartanShear, shearYX] = -2 • shearYX`. -/
theorem shear_sl2_lie_bracket_closure :
    vectorFieldBracket shearXYField shearYXField = cartanShearField ∧
      vectorFieldBracket shearXYField shearYXField ≠ 0 ∧
      vectorFieldBracket cartanShearField shearXYField = (2 : ℝ) • shearXYField ∧
      vectorFieldBracket cartanShearField shearYXField = (-2 : ℝ) • shearYXField := by
  have h1 : vectorFieldBracket shearXYField shearYXField = cartanShearField := by
    funext x
    rw [vectorFieldBracket, shearXYField_eq_clm, shearYXField_eq_clm,
      fderiv_linear_space shearYXCLM, fderiv_linear_space shearXYCLM]
    ext i
    fin_cases i <;> simp [shearXYCLM, shearYXCLM, cartanShearField]
  have hne : vectorFieldBracket shearXYField shearYXField ≠ 0 := by
    rw [h1]
    intro h0
    have h00 := congrFun (congrFun h0 ![1, 0, 0]) 0
    norm_num [cartanShearField] at h00
  have h2 : vectorFieldBracket cartanShearField shearXYField = (2 : ℝ) • shearXYField := by
    funext x
    rw [vectorFieldBracket, shearXYField_eq_clm, cartanShearField_eq_clm,
      fderiv_linear_space shearXYCLM, fderiv_linear_space cartanShearCLM]
    ext i
    fin_cases i
    all_goals
      simp [shearXYCLM, cartanShearCLM]
      try ring
  have h3 : vectorFieldBracket cartanShearField shearYXField = (-2 : ℝ) • shearYXField := by
    funext x
    rw [vectorFieldBracket, shearYXField_eq_clm, cartanShearField_eq_clm,
      fderiv_linear_space shearYXCLM, fderiv_linear_space cartanShearCLM]
    ext i
    fin_cases i
    all_goals
      simp [shearYXCLM, cartanShearCLM]
      try ring
  exact ⟨h1, hne, h2, h3⟩

/-- Concrete 3-step bracket tower generators realizing non-abelian higher-grade emergence. -/
def step1Field : Space → Space := fun _ => ![1, 0, 0]
def step2Field : Space → Space := fun x => ![0, x 0, 0]
def step3Field : Space → Space := fun x => ![0, 0, x 1]

def step2CLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 0 : Space →L[ℝ] ℝ).smulRight ![0, 1, 0]

def step3CLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 1 : Space →L[ℝ] ℝ).smulRight ![0, 0, 1]

theorem step2Field_eq_clm : step2Field = (step2CLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [step2Field, step2CLM]

theorem step3Field_eq_clm : step3Field = (step3CLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [step3Field, step3CLM]

/-- Concrete Chow–Rashevskii nested-bracket emergence on `Space`:
`[step1, step2] = ∂₁ ≠ 0` and `[[step1, step2], step3] = ∂₂ ≠ 0`, spanning all 3 directions. -/
theorem nested_bracket_emergence_step3 :
    vectorFieldBracket step1Field step2Field = (fun _ => ![0, 1, 0]) ∧
      vectorFieldBracket step1Field step2Field ≠ 0 ∧
      vectorFieldBracket (vectorFieldBracket step1Field step2Field) step3Field =
        (fun _ => ![0, 0, 1]) ∧
      vectorFieldBracket (vectorFieldBracket step1Field step2Field) step3Field ≠ 0 := by
  have hb12 : vectorFieldBracket step1Field step2Field = fun _ => ![0, 1, 0] := by
    funext x
    have hconst : fderiv ℝ step1Field x = 0 := by
      change fderiv ℝ (fun _ : Space => (![1, 0, 0] : Space)) x = 0
      exact (hasFDerivAt_const (𝕜 := ℝ) (E := Space) (![1, 0, 0] : Space) x).fderiv
    rw [vectorFieldBracket, hconst, step2Field_eq_clm, fderiv_linear_space step2CLM]
    ext i
    fin_cases i <;> simp [step1Field, step2CLM]
  have hb12_ne : vectorFieldBracket step1Field step2Field ≠ 0 := by
    rw [hb12]
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    norm_num at h01
  have hb123 :
      vectorFieldBracket (vectorFieldBracket step1Field step2Field) step3Field =
        fun _ => ![0, 0, 1] := by
    rw [hb12]
    funext x
    have hconst : fderiv ℝ (fun _ : Space => (![0, 1, 0] : Space)) x = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (E := Space) (![0, 1, 0] : Space) x).fderiv
    rw [vectorFieldBracket, hconst, step3Field_eq_clm, fderiv_linear_space step3CLM]
    ext i
    fin_cases i <;> simp [step3CLM]
  have hb123_ne :
      vectorFieldBracket (vectorFieldBracket step1Field step2Field) step3Field ≠ 0 := by
    rw [hb123]
    intro h0
    have h02 := congrFun (congrFun h0 0) 2
    norm_num at h02
  exact ⟨hb12, hb12_ne, hb123, hb123_ne⟩

end ConcreteBracketTower

section KleinFn8ForwardSemigroup

/-- Forward-time submonoid generated by `smoothFlowHom s t` for `0 ≤ t` inside
`smoothDiffeomorphismSubgroup Space`. -/
def beltramiForwardSubmonoid (s : ℝ) : Submonoid (smoothDiffeomorphismSubgroup Space) :=
  Submonoid.closure {φ | ∃ t : ℝ, 0 ≤ t ∧ φ = smoothFlowHom s (Multiplicative.ofAdd t)}

theorem beltramiForwardSubmonoid_le_sdiff (s : ℝ) :
    beltramiForwardSubmonoid s ≤ (sdiffSubgroup (volume : Measure Space)).toSubmonoid := by
  rw [beltramiForwardSubmonoid, Submonoid.closure_le]
  rintro _ ⟨t, _, rfl⟩
  change smoothFlowHom s (Multiplicative.ofAdd t) ∈ sdiffSubgroup (volume : Measure Space)
  rw [sdiffSubgroup_eq_measure_stabilizer]
  exact smoothFlowHom_mem_stabilizer s (Multiplicative.ofAdd t)

private theorem flow_one_nonneg_x0_closure (φ : smoothDiffeomorphismSubgroup Space)
    (hφ : φ ∈ beltramiForwardSubmonoid 1) :
    ∀ x : Space, x 2 = 0 → x 0 ≤ φ.val x 0 ∧ φ.val x 2 = x 2 := by
  induction hφ using Submonoid.closure_induction with
  | mem ψ hψ =>
      rcases hψ with ⟨t, ht, rfl⟩
      intro x hx2
      change x 0 ≤ flow 1 t x 0 ∧ flow 1 t x 2 = x 2
      simp only [flow, hx2, Real.cos_zero, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_two]
      exact ⟨le_add_of_nonneg_right ht, rfl⟩
  | one =>
      intro x _
      exact ⟨le_rfl, rfl⟩
  | mul ψ₁ ψ₂ _ _ ih₁ ih₂ =>
      intro x hx2
      have h2 := ih₂ x hx2
      have h1 := ih₁ (ψ₂.val x) (h2.2.trans hx2)
      exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩

/-- **Klein 1893 Fn. 8 Irreversibility inside `SDiff(Space, volume)`**:
forward-time composition closes a submonoid inside `SDiff(Space, volume)` that contains
`smoothFlowHom 1 1` yet fails to contain its inverse `smoothFlowHom 1 (-1)`. -/
theorem klein_fn8_beltrami_forward_submonoid_not_group :
    smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)) ∈ beltramiForwardSubmonoid 1 ∧
      (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)))⁻¹ ∉ beltramiForwardSubmonoid 1 := by
  refine ⟨Submonoid.subset_closure ⟨1, zero_le_one, rfl⟩, ?_⟩
  intro hinv
  have h0 := (flow_one_nonneg_x0_closure _ hinv (0 : Space) rfl).1
  have hval :
      ((smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)))⁻¹).val (0 : Space) 0 = -1 := by
    have hinveq :
        (smoothFlowHom 1 (Multiplicative.ofAdd (1 : ℝ)))⁻¹ =
          smoothFlowHom 1 (Multiplicative.ofAdd (-1 : ℝ)) := by
      rw [← (smoothFlowHom 1).map_inv]
      rfl
    rw [hinveq]
    change flow 1 (-1 : ℝ) (0 : Space) 0 = -1
    simp [flow]
  rw [hval] at h0
  simp only [Pi.zero_apply] at h0
  linarith

end KleinFn8ForwardSemigroup

end InfinitesimalBracketAndKleinFn8

/-! ## 11. Ray / Conformal Time-Reparametrization Normalizer `Norm_G^{ray}(X)` (R2.2) -/

section RayNormalizerAndTimeReparametrization

section GeneralRayNormalizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Constructive `DistribMulAction` of `smoothDiffeomorphismSubgroup E` on vector fields `E → E`. -/
instance smoothDiffeomorphismVectorFieldDistribMulAction :
    DistribMulAction (smoothDiffeomorphismSubgroup E) (E → E) where
  smul_zero := pushforwardVectorField_zero
  smul_add := pushforwardVectorField_add

/-- Constructive scalar-pushforward commutation `(φ • (c • X)) = c • (φ • X)`. -/
instance smoothDiffeomorphismVectorFieldSMulCommClass :
    SMulCommClass (smoothDiffeomorphismSubgroup E) ℝ (E → E) where
  smul_comm φ c X := pushforwardVectorField_smul_real φ c X

end GeneralRayNormalizer

section GenericRayNormalizer

variable (K G : Type*) {V : Type*} [CommRing K] [Group G] [AddCommGroup V] [Module K V]
  [DistribMulAction G V] [SMulCommClass G K V]

/-- Choice-free generic ray normalizer `Norm_G^{ray}(X) := {g ∈ G | ∃ c : Kˣ, g • X = (c : K) • X}`
over an arbitrary commutative ring `K` (depends only on `{propext}`, zero `Classical.choice`). -/
def genericRayNormalizer (X : V) : Subgroup G where
  carrier := {g | ∃ c : Kˣ, g • X = (c : K) • X}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [mul_smul, hd, smul_comm, hc, smul_smul, Units.val_mul, mul_comm]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h1 : g⁻¹ • (g • X) = g⁻¹ • ((c : K) • X) := congrArg (fun v => g⁻¹ • v) hc
    rw [inv_smul_smul, smul_comm] at h1
    have h2 := congrArg (fun v : V => ((c⁻¹ : Kˣ) : K) • v) h1.symm
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
    exact h2

@[simp] theorem mem_genericRayNormalizer_iff (X : V) (g : G) :
    g ∈ genericRayNormalizer K G X ↔ ∃ c : Kˣ, g • X = (c : K) • X := Iff.rfl

/-- Choice-free inclusion `Stab_G(X) ≤ genericRayNormalizer K G X`. -/
theorem generic_stabilizer_le_rayNormalizer (X : V) :
    MulAction.stabilizer G X ≤ genericRayNormalizer K G X := by
  intro g hg
  refine ⟨1, ?_⟩
  rw [MulAction.mem_stabilizer_iff] at hg
  simp [hg]

/-- Choice-free normality of `Stab_G(X)` inside `genericRayNormalizer K G X`. -/
instance generic_stabilizer_normal_in_rayNormalizer (X : V) :
    ((MulAction.stabilizer G X).subgroupOf (genericRayNormalizer K G X)).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff] at hn ⊢
    obtain ⟨c, hc⟩ := g.property
    have hginv : g.1⁻¹ • X = ((c⁻¹ : Kˣ) : K) • X := by
      have h1 : g.1⁻¹ • (g.1 • X) = g.1⁻¹ • ((c : K) • X) := congrArg (fun v => g.1⁻¹ • v) hc
      rw [inv_smul_smul, smul_comm] at h1
      have h2 := congrArg (fun v : V => ((c⁻¹ : Kˣ) : K) • v) h1.symm
      rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h2
      exact h2
    change (g.1 * n.1 * g.1⁻¹) • X = X
    rw [mul_assoc, mul_smul, mul_smul, hginv, smul_comm n.1, hn, smul_comm g.1, hc, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

end GenericRayNormalizer

section AbstractRayNormalizer

variable (G : Type*) {V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- **Ray Normalizer** `Norm_G^{ray}(X) := {g ∈ G | ∃ c : ℝˣ, g • X = (c : ℝ) • X}`. -/
def rayNormalizer (X : V) : Subgroup G :=
  genericRayNormalizer ℝ G X

@[simp] theorem mem_rayNormalizer_iff (X : V) (g : G) :
    g ∈ rayNormalizer G X ↔ ∃ c : ℝˣ, g • X = (c : ℝ) • X := Iff.rfl

/-- Point stabilizer sits inside the ray normalizer (`Stab_G(X) ≤ Norm_G^{ray}(X)`). -/
theorem stabilizer_le_rayNormalizer (X : V) :
    MulAction.stabilizer G X ≤ rayNormalizer G X :=
  generic_stabilizer_le_rayNormalizer ℝ G X

/-- Unconditional normality of `Stab_G(X)` inside `Norm_G^{ray}(X)`. -/
instance stabilizer_normal_in_rayNormalizer (X : V) :
    ((MulAction.stabilizer G X).subgroupOf (rayNormalizer G X)).Normal :=
  generic_stabilizer_normal_in_rayNormalizer ℝ G X

/-- Uniqueness of the ray scale factor when `[NoZeroSMulDivisors ℝ V]` and `X ≠ 0`. -/
theorem rayScale_unique_of_noZeroSMulDivisors [NoZeroSMulDivisors ℝ V]
    {X : V} (hX : X ≠ 0) {c₁ c₂ : ℝˣ} (h : (c₁ : ℝ) • X = (c₂ : ℝ) • X) :
    c₁ = c₂ := by
  apply Units.ext
  exact smul_left_injective ℝ hX h

/-- Constructive ray-scale homomorphism `Norm_G^{ray}(X) →* ℝˣ` extracted without
`Classical.choose` via any nonzero linear functional witness `ℓ X ≠ 0`. -/
def rayScaleHom (X : V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ X ≠ 0) :
    rayNormalizer G X →* ℝˣ where
  toFun g := Units.mk0 (ℓ (g.1 • X) / ℓ X) (by
    obtain ⟨c, hc⟩ := g.property
    rw [hc, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hℓ]
    exact c.ne_zero)
  map_one' := by
    apply Units.ext
    change ℓ ((1 : G) • X) / ℓ X = 1
    rw [one_smul, div_self hℓ]
  map_mul' g h := by
    obtain ⟨c, hc⟩ := g.property
    obtain ⟨d, hd⟩ := h.property
    have hgh : (g * h).1 • X = ((c * d : ℝˣ) : ℝ) • X := by
      change (g.1 * h.1) • X = _
      rw [mul_smul, hd, smul_comm, hc, smul_smul, Units.val_mul, mul_comm]
    apply Units.ext
    change ℓ ((g * h).1 • X) / ℓ X = (ℓ (g.1 • X) / ℓ X) * (ℓ (h.1 • X) / ℓ X)
    rw [hgh, hc, hd, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      mul_div_cancel_right₀ _ hℓ, mul_div_cancel_right₀ _ hℓ, mul_div_cancel_right₀ _ hℓ,
      Units.val_mul]

/-- Exact evaluation of `rayScaleHom` on any ray symmetry `g • X = c • X`. -/
theorem rayScaleHom_apply_eq_scale (X : V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ X ≠ 0)
    {g : rayNormalizer G X} {c : ℝˣ} (hc : g.1 • X = (c : ℝ) • X) :
    rayScaleHom G X ℓ hℓ g = c := by
  apply Units.ext
  change ℓ (g.1 • X) / ℓ X = c
  rw [hc, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ hℓ]

/-- The kernel of `rayScaleHom` is precisely `Stab_G(X)` inside `Norm_G^{ray}(X)`. -/
theorem rayScaleHom_ker_eq_stabilizer (X : V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ X ≠ 0) :
    (rayScaleHom G X ℓ hℓ).ker = (MulAction.stabilizer G X).subgroupOf (rayNormalizer G X) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, MulAction.mem_stabilizer_iff]
  constructor
  · intro hker
    obtain ⟨c, hc⟩ := g.property
    have hc1 : c = 1 := (rayScaleHom_apply_eq_scale G X ℓ hℓ hc).symm.trans hker
    rw [hc, hc1, Units.val_one, one_smul]
  · intro hstab
    apply rayScaleHom_apply_eq_scale G X ℓ hℓ
    simpa using hstab

/-- Quotient isomorphism `Norm_G^{ray}(X) ⧸ Stab_G(X) ≃* (rayScaleHom G X ℓ hℓ).range`. -/
def rayNormalizer_quotient_stabilizer_equiv_range (X : V) (ℓ : V →ₗ[ℝ] ℝ) (hℓ : ℓ X ≠ 0) :
    rayNormalizer G X ⧸ (MulAction.stabilizer G X).subgroupOf (rayNormalizer G X) ≃*
      (rayScaleHom G X ℓ hℓ).range :=
  (QuotientGroup.quotientMulEquivOfEq (rayScaleHom_ker_eq_stabilizer G X ℓ hℓ).symm).trans
    (QuotientGroup.quotientKerEquivRange (rayScaleHom G X ℓ hℓ))

end AbstractRayNormalizer

section VectorFieldAndFlowRayNormalizer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ray normalizer of a vector field `X : E → E` inside `smoothDiffeomorphismSubgroup E`. -/
abbrev vectorFieldRayNormalizer (X : E → E) : Subgroup (smoothDiffeomorphismSubgroup E) :=
  rayNormalizer (smoothDiffeomorphismSubgroup E) X

theorem vectorFieldSymmetrySubgroup_le_rayNormalizer (X : E → E) :
    vectorFieldSymmetrySubgroup X ≤ vectorFieldRayNormalizer X :=
  stabilizer_le_rayNormalizer (smoothDiffeomorphismSubgroup E) X

/-- Conformal time-reparametrization `t ↦ Φ(c * t)` of a 1-parameter group `Φ`. -/
def rescaleFlow {G : Type*} [Group G] (c : ℝ) (Φ : Multiplicative ℝ →* G) :
    Multiplicative ℝ →* G where
  toFun t := Φ (Multiplicative.ofAdd (c * t.toAdd))
  map_one' := by
    change Φ (Multiplicative.ofAdd (c * (0 : ℝ))) = 1
    rw [mul_zero]
    exact Φ.map_one
  map_mul' t r := by
    change Φ (Multiplicative.ofAdd (c * (t.toAdd + r.toAdd))) =
      Φ (Multiplicative.ofAdd (c * t.toAdd)) * Φ (Multiplicative.ofAdd (c * r.toAdd))
    rw [mul_add, ofAdd_add, Φ.map_mul]

@[simp] theorem rescaleFlow_apply {G : Type*} [Group G] (c : ℝ)
    (Φ : Multiplicative ℝ →* G) (t : Multiplicative ℝ) :
    rescaleFlow c Φ t = Φ (Multiplicative.ofAdd (c * t.toAdd)) := rfl

theorem rescaleFlow_one {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) :
    rescaleFlow 1 Φ = Φ := by
  ext t
  simp

theorem rescaleFlow_rescaleFlow {G : Type*} [Group G] (c d : ℝ)
    (Φ : Multiplicative ℝ →* G) :
    rescaleFlow c (rescaleFlow d Φ) = rescaleFlow (c * d) Φ := by
  apply DFunLike.ext
  intro t
  change Φ (Multiplicative.ofAdd (d * (c * t.toAdd))) =
    Φ (Multiplicative.ofAdd ((c * d) * t.toAdd))
  rw [← mul_assoc, mul_comm d c]

theorem conjFlow_rescaleFlow {G : Type*} [Group G] (g : G) (c : ℝ)
    (Φ : Multiplicative ℝ →* G) :
    g • rescaleFlow c Φ = rescaleFlow c (g • Φ) := by
  ext t
  rfl

/-- **Flow Ray / Time-Reparametrization Normalizer**:
`Norm_G^{ray}(Φ) := {g ∈ G | ∃ c : ℝˣ, g • Φ = rescaleFlow (c : ℝ) Φ}`. -/
def flowRayNormalizer {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Subgroup G where
  carrier := {g | ∃ c : ℝˣ, g • Φ = rescaleFlow (c : ℝ) Φ}
  one_mem' := ⟨1, by simp [rescaleFlow_one]⟩
  mul_mem' := by
    rintro g h ⟨c, hc⟩ ⟨d, hd⟩
    refine ⟨c * d, ?_⟩
    rw [mul_smul, hd, conjFlow_rescaleFlow, hc, rescaleFlow_rescaleFlow, Units.val_mul, mul_comm]
  inv_mem' := by
    rintro g ⟨c, hc⟩
    refine ⟨c⁻¹, ?_⟩
    have h1 : g⁻¹ • (g • Φ) = g⁻¹ • rescaleFlow (c : ℝ) Φ := congrArg (fun Ψ => g⁻¹ • Ψ) hc
    rw [inv_smul_smul, conjFlow_rescaleFlow] at h1
    have h2 := congrArg (rescaleFlow ((c⁻¹ : ℝˣ) : ℝ)) h1.symm
    rw [rescaleFlow_rescaleFlow, Units.val_inv_eq_inv_val, inv_mul_cancel₀ c.ne_zero,
      rescaleFlow_one] at h2
    exact h2.trans (by rw [Units.val_inv_eq_inv_val])

theorem flowSymmetrySubgroup_le_flowRayNormalizer {G : Type*} [Group G]
    (Φ : Multiplicative ℝ →* G) :
    flowSymmetrySubgroup Φ ≤ flowRayNormalizer Φ := by
  intro g hg
  refine ⟨1, ?_⟩
  rw [flowSymmetrySubgroup, MulAction.mem_stabilizer_iff] at hg
  rw [hg, Units.val_one, rescaleFlow_one]

/-- Every ray / time-reparametrization symmetry of a generated flow `Φ` lies in the ray normalizer
of its infinitesimal generator `X` at `t = 0`. -/
theorem flowRayNormalizer_le_vectorFieldRayNormalizer
    (Φ : Multiplicative ℝ →* smoothDiffeomorphismSubgroup E) (X : E → E)
    (hgen : ∀ x : E,
      HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val x) (X x) 0) :
    flowRayNormalizer Φ ≤ vectorFieldRayNormalizer X := by
  intro φ hφ
  obtain ⟨c, hc⟩ := hφ
  refine ⟨c, ?_⟩
  funext y
  have h1 : HasDerivAt (fun t : ℝ => ((φ • Φ) (Multiplicative.ofAdd t)).val y) ((φ • X) y) 0 :=
    hasDerivAt_conjFlow_zero φ Φ X y (hgen (φ.val.symm y))
  have h2 :
      HasDerivAt (fun t : ℝ => (rescaleFlow (c : ℝ) Φ (Multiplicative.ofAdd t)).val y)
        (((c : ℝ) • X) y) 0 := by
    have hmul : HasDerivAt (fun t : ℝ => (c : ℝ) * t) (c : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (c : ℝ)
    have hgen0 : HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val y) (X y) ((c : ℝ) * 0) := by
      simpa [mul_zero] using hgen y
    change HasDerivAt ((fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val y) ∘
        fun t : ℝ => (c : ℝ) * t) ((c : ℝ) • X y) 0
    exact hgen0.scomp (0 : ℝ) hmul
  rw [hc] at h1
  exact h1.unique h2

end VectorFieldAndFlowRayNormalizer

section BeltramiRayWitness

/-- Involutive reflection `(x₀, x₁, x₂) ↦ (-x₀, -x₁, x₂)` on `Space = Fin 3 → ℝ`. -/
def flipXYHomeomorph : Space ≃ₜ Space where
  toFun x := ![-x 0, -x 1, x 2]
  invFun x := ![-x 0, -x 1, x 2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp <;> fun_prop

/-- Smooth reflection `flipXYDiffeo ∈ smoothDiffeomorphismSubgroup Space`. -/
def flipXYDiffeo : smoothDiffeomorphismSubgroup Space :=
  ⟨flipXYHomeomorph,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [flipXYHomeomorph] <;> fun_prop,
    by
      apply contDiff_pi.2
      intro i
      fin_cases i <;> dsimp [flipXYHomeomorph] <;> fun_prop⟩

/-- Continuous linear map realizing `flipXYDiffeo`. -/
def flipXYCLM : Space →L[ℝ] Space :=
  ContinuousLinearMap.pi
    ![-(ContinuousLinearMap.proj 0), -(ContinuousLinearMap.proj 1),
      ContinuousLinearMap.proj 2]

theorem flipXYDiffeo_apply_eq_clm :
    (flipXYDiffeo.val : Space → Space) = flipXYCLM := by
  ext x i
  fin_cases i <;> simp [flipXYDiffeo, flipXYHomeomorph, flipXYCLM]

theorem flipXYDiffeo_fderiv (x v : Space) :
    fderiv ℝ (flipXYDiffeo.val : Space → Space) x v = ![-v 0, -v 1, v 2] := by
  rw [flipXYDiffeo_apply_eq_clm, flipXYCLM.hasFDerivAt.fderiv]
  ext i
  fin_cases i <;> simp [flipXYCLM]

/-- `flipXYDiffeo` reverses the Beltrami velocity field (`flipXYDiffeo • velocity s = -velocity s`)
for every parameter `s : ℝ`. -/
theorem flipXYDiffeo_pushforward_velocity (s : ℝ) :
    flipXYDiffeo • velocity s = ((-1 : ℝˣ) : ℝ) • velocity s := by
  funext y
  rw [pushforwardVectorField_smul_eq, flipXYDiffeo_fderiv]
  have hsymm2 : flipXYDiffeo.val.symm y 2 = y 2 := rfl
  ext i
  fin_cases i <;> simp [velocity, hsymm2]

/-- `flipXYDiffeo` conjugates the Beltrami flow to its time-reversal (`c = -1`) for all `s : ℝ`. -/
theorem flipXYDiffeo_conj_smoothFlowHom (s : ℝ) :
    flipXYDiffeo • smoothFlowHom s = rescaleFlow ((-1 : ℝˣ) : ℝ) (smoothFlowHom s) := by
  apply DFunLike.ext
  intro t
  apply Subtype.ext
  apply Homeomorph.ext
  intro y
  have hsymm : flipXYDiffeo.val.symm y = ![-y 0, -y 1, y 2] := rfl
  have hinv_eq : flipXYDiffeo⁻¹ = flipXYDiffeo := by
    apply Subtype.ext
    apply Homeomorph.ext
    intro x
    ext i
    fin_cases i <;> rfl
  have hneg : ((-1 : ℝˣ) : ℝ) * t.toAdd = -t.toAdd := by simp
  change flipXYDiffeo.val ((smoothFlowHom s t).val ((flipXYDiffeo⁻¹).val y)) =
    (smoothFlowHom s (Multiplicative.ofAdd (((-1 : ℝˣ) : ℝ) * t.toAdd))).val y
  rw [hinv_eq, hneg]
  change flipXYHomeomorph (flow s t.toAdd (flipXYHomeomorph y)) = flow s (-t.toAdd) y
  ext i
  fin_cases i <;> simp [flipXYHomeomorph, flow] <;> ring

theorem flipXYDiffeo_mem_flowRayNormalizer (s : ℝ) :
    flipXYDiffeo ∈ flowRayNormalizer (smoothFlowHom s) :=
  ⟨-1, flipXYDiffeo_conj_smoothFlowHom s⟩

theorem flipXYDiffeo_mem_vectorFieldRayNormalizer (s : ℝ) :
    flipXYDiffeo ∈ vectorFieldRayNormalizer (velocity s) :=
  ⟨-1, flipXYDiffeo_pushforward_velocity s⟩

theorem flipXYDiffeo_not_mem_vectorFieldSymmetry (s : ℝ) :
    flipXYDiffeo ∉ vectorFieldSymmetrySubgroup (velocity s) := by
  intro hfix
  have h0 := congrFun (congrFun hfix (0 : Space)) 0
  rw [flipXYDiffeo_pushforward_velocity] at h0
  simp [velocity] at h0
  norm_num at h0

theorem flipXYDiffeo_not_mem_flowSymmetry (s : ℝ) :
    flipXYDiffeo ∉ flowSymmetrySubgroup (smoothFlowHom s) := fun h =>
  flipXYDiffeo_not_mem_vectorFieldSymmetry s
    (flowSymmetrySubgroup_le_vectorFieldSymmetrySubgroup
      (smoothFlowHom s) (velocity s) (hasDerivAt_smoothFlowHom_zero s) h)

/-- **Strict Ray-Normalizer Inclusion**: for every `s : ℝ`, `vectorFieldSymmetrySubgroup (velocity s)`
is strictly smaller than `vectorFieldRayNormalizer (velocity s)`. -/
theorem vectorFieldSymmetrySubgroup_lt_vectorFieldRayNormalizer (s : ℝ) :
    vectorFieldSymmetrySubgroup (velocity s) < vectorFieldRayNormalizer (velocity s) := by
  rw [lt_iff_le_and_ne]
  refine ⟨vectorFieldSymmetrySubgroup_le_rayNormalizer (velocity s), ?_⟩
  intro heq
  exact flipXYDiffeo_not_mem_vectorFieldSymmetry s
    (heq ▸ flipXYDiffeo_mem_vectorFieldRayNormalizer s)

/-- **Strict Flow Ray-Normalizer Inclusion**: for every `s : ℝ`, `flowSymmetrySubgroup (smoothFlowHom s)`
is strictly smaller than `flowRayNormalizer (smoothFlowHom s)`. -/
theorem flowSymmetrySubgroup_lt_flowRayNormalizer (s : ℝ) :
    flowSymmetrySubgroup (smoothFlowHom s) < flowRayNormalizer (smoothFlowHom s) := by
  rw [lt_iff_le_and_ne]
  refine ⟨flowSymmetrySubgroup_le_flowRayNormalizer (smoothFlowHom s), ?_⟩
  intro heq
  exact flipXYDiffeo_not_mem_flowSymmetry s (heq ▸ flipXYDiffeo_mem_flowRayNormalizer s)

end BeltramiRayWitness

end RayNormalizerAndTimeReparametrization

/-! ## 12. Klein 1893 Footnote 8 Separation: Finite Groups vs. Forward-Time Submonoids (R2.3) -/

section KleinFootnote8ContinuousFlowSeparation

/-- `ArnoldInformationGeometry.smoothFlowHom s` is injective for every `s : ℝ`. -/
theorem smoothFlowHom_injective (s : ℝ) : Function.Injective (smoothFlowHom s) := by
  intro t r h
  apply flowHom_injective s
  apply Subtype.ext
  exact congrArg (fun φ : smoothDiffeomorphismSubgroup Space => φ.val) h

section GenericFootnote8Separation

/-- Choice-free generic forward-time submonoid `{Φ(t) | 0 ≤ t}` over an arbitrary linearly
ordered commutative additive group `A`. -/
def genericForwardFlowSubmonoid {A G : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [Group G] (Φ : Multiplicative A →* G) : Submonoid G where
  carrier := {g | ∃ t : A, 0 ≤ t ∧ Φ (Multiplicative.ofAdd t) = g}
  one_mem' := ⟨0, le_rfl, Φ.map_one⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, rfl⟩
    refine ⟨t₁ + t₂, add_nonneg ht₁ ht₂, ?_⟩
    rw [ofAdd_add, Φ.map_mul]

/-- Choice-free generic strict forward-time semigroup `{Φ(t) | 0 < t}` over `A`. -/
def genericStrictForwardFlowSet {A G : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [Group G] (Φ : Multiplicative A →* G) : Set G :=
  {g | ∃ t : A, 0 < t ∧ Φ (Multiplicative.ofAdd t) = g}

/-- Choice-free image set `Set.range Φ` (avoiding `MonoidHom.range` `Classical.choice`). -/
def genericFlowRangeSet {T G : Type*} [Group T] [Group G] (Φ : T →* G) : Set G :=
  Set.range Φ

/-- Choice-free Klein 1893 Fn. 8 countermodel for strict forward-time semigroups over any
ordered additive group `A` with witness `0 < a` (depends only on `{propext, Quot.sound}`). -/
theorem generic_strictForwardSet_fn8_countermodel {A G : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [Group G] {Φ : Multiplicative A →* G} (hΦ : Function.Injective Φ)
    (a : A) (ha : 0 < a) :
    (genericStrictForwardFlowSet Φ).Nonempty ∧
      (∀ x ∈ genericStrictForwardFlowSet Φ, ∀ y ∈ genericStrictForwardFlowSet Φ,
        x * y ∈ genericStrictForwardFlowSet Φ) ∧
      (1 : G) ∉ genericStrictForwardFlowSet Φ ∧
      ∀ g ∈ genericStrictForwardFlowSet Φ, g⁻¹ ∉ genericStrictForwardFlowSet Φ := by
  refine ⟨⟨Φ (Multiplicative.ofAdd a), a, ha, rfl⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    refine ⟨t₁ + t₂, add_pos ht₁ ht₂, ?_⟩
    rw [ofAdd_add, Φ.map_mul]
  · rintro ⟨t, ht, h1⟩
    have h0 : (Multiplicative.ofAdd t : Multiplicative A) = (1 : Multiplicative A) :=
      hΦ (h1.trans Φ.map_one.symm)
    have ht0 : t = 0 := h0
    exact lt_irrefl 0 (ht0 ▸ ht)
  · rintro _ ⟨t, ht, rfl⟩ ⟨r, hr, hinv⟩
    have hinv_eq : (Φ (Multiplicative.ofAdd t))⁻¹ = Φ (Multiplicative.ofAdd (-t)) := by
      rw [← Φ.map_inv]
      rfl
    rw [hinv_eq] at hinv
    have hrneg : r = -t := hΦ hinv
    have hsum : 0 < t + r := add_pos ht hr
    rw [hrneg, add_neg_cancel] at hsum
    exact lt_irrefl 0 hsum

/-- Choice-free Klein 1893 Fn. 8 countermodel for forward-time submonoids over any ordered
additive group `A` with witness `0 < a` (depends only on `{propext, Quot.sound}`). -/
theorem generic_forwardSubmonoid_not_group {A G : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [Group G] {Φ : Multiplicative A →* G} (hΦ : Function.Injective Φ)
    (a : A) (ha : 0 < a) :
    (1 : G) ∈ genericForwardFlowSubmonoid Φ ∧
      (∀ x ∈ genericForwardFlowSubmonoid Φ, ∀ y ∈ genericForwardFlowSubmonoid Φ,
        x * y ∈ genericForwardFlowSubmonoid Φ) ∧
      ∃ g ∈ genericForwardFlowSubmonoid Φ, g⁻¹ ∉ genericForwardFlowSubmonoid Φ := by
  refine ⟨(genericForwardFlowSubmonoid Φ).one_mem,
    fun _ hx _ hy => (genericForwardFlowSubmonoid Φ).mul_mem hx hy,
    Φ (Multiplicative.ofAdd a), ⟨a, le_of_lt ha, rfl⟩, ?_⟩
  rintro ⟨r, hr, hinv⟩
  have hinv_eq : (Φ (Multiplicative.ofAdd a))⁻¹ = Φ (Multiplicative.ofAdd (-a)) := by
    rw [← Φ.map_inv]
    rfl
  rw [hinv_eq] at hinv
  have hrneg : r = -a := hΦ hinv
  have hsum : 0 < a + r := add_pos_of_pos_of_nonneg ha hr
  rw [hrneg, add_neg_cancel] at hsum
  exact lt_irrefl 0 hsum

/-- Choice-free restoration of `1` and inverses on the full group range `genericFlowRangeSet Φ`
(depends only on `{propext}`). -/
theorem generic_flow_range_set_has_one_and_inv {T G : Type*} [Group T] [Group G] (Φ : T →* G) :
    (1 : G) ∈ genericFlowRangeSet Φ ∧ ∀ g ∈ genericFlowRangeSet Φ, g⁻¹ ∈ genericFlowRangeSet Φ :=
  ⟨⟨1, Φ.map_one⟩, by rintro _ ⟨t, rfl⟩; exact ⟨t⁻¹, Φ.map_inv t⟩⟩

end GenericFootnote8Separation

/-- Forward-time submonoid `{Φ(t) | 0 ≤ t}` of a 1-parameter group `Φ : Multiplicative ℝ →* G`. -/
def forwardFlowSubmonoid {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Submonoid G :=
  genericForwardFlowSubmonoid Φ

/-- Strict forward-time semigroup `{Φ(t) | 0 < t}` of a 1-parameter group `Φ`. -/
def strictForwardFlowSet {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) : Set G :=
  genericStrictForwardFlowSet Φ

/-- **Klein 1893 Fn. 8 Continuous Countermodel (Strict Forward-Time Semigroup)**:
for any injective 1-parameter group `Φ`, `strictForwardFlowSet Φ` is nonempty and closed under
multiplication, yet contains neither `1` nor any inverse. -/
theorem strictForwardFlowSet_fn8_countermodel {G : Type*} [Group G]
    {Φ : Multiplicative ℝ →* G} (hΦ : Function.Injective Φ) :
    (strictForwardFlowSet Φ).Nonempty ∧
      (∀ a ∈ strictForwardFlowSet Φ, ∀ b ∈ strictForwardFlowSet Φ,
        a * b ∈ strictForwardFlowSet Φ) ∧
      (1 : G) ∉ strictForwardFlowSet Φ ∧
      ∀ g ∈ strictForwardFlowSet Φ, g⁻¹ ∉ strictForwardFlowSet Φ :=
  generic_strictForwardSet_fn8_countermodel hΦ (1 : ℝ) zero_lt_one

/-- **Klein 1893 Fn. 8 Continuous Countermodel (Forward-Time Submonoid)**:
for any injective 1-parameter group `Φ`, `forwardFlowSubmonoid Φ` contains `1` and is closed under
`*`, yet fails to contain the inverse of `Φ(1)`. -/
theorem forwardFlowSubmonoid_not_group {G : Type*} [Group G]
    {Φ : Multiplicative ℝ →* G} (hΦ : Function.Injective Φ) :
    (1 : G) ∈ forwardFlowSubmonoid Φ ∧
      (∀ a ∈ forwardFlowSubmonoid Φ, ∀ b ∈ forwardFlowSubmonoid Φ,
        a * b ∈ forwardFlowSubmonoid Φ) ∧
      ∃ g ∈ forwardFlowSubmonoid Φ, g⁻¹ ∉ forwardFlowSubmonoid Φ :=
  generic_forwardSubmonoid_not_group hΦ (1 : ℝ) zero_lt_one

/-- The full 1-parameter group `Φ.range : Subgroup G` restores both identity and inverses. -/
theorem flow_range_has_one_and_inv {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) :
    (1 : G) ∈ Φ.range ∧ ∀ g ∈ Φ.range, g⁻¹ ∈ Φ.range :=
  ⟨Φ.range.one_mem, fun _ hg => Φ.range.inv_mem hg⟩

theorem forwardFlowSubmonoid_smoothFlowHom_le_sdiff (s : ℝ) :
    forwardFlowSubmonoid (smoothFlowHom s) ≤ (sdiffSubgroup (volume : Measure Space)).toSubmonoid := by
  rintro _ ⟨t, _, rfl⟩
  change smoothFlowHom s (Multiplicative.ofAdd t) ∈ sdiffSubgroup (volume : Measure Space)
  rw [sdiffSubgroup_eq_measure_stabilizer]
  exact smoothFlowHom_mem_stabilizer s (Multiplicative.ofAdd t)

/-- **Unifying Klein 1893 Footnote 8 Theorem (Finite Groups vs. Discrete & Continuous Flow
Submonoids)**: contrasts `klein_fn8_finite_mul_closed_has_one_and_inv` (finite groups) with both
`klein_fn8_infinite_perm_countermodel` (`Equiv.Perm ℤ`) and the continuous Beltrami forward-time
flow submonoid/semigroup inside `SDiff(Space, volume)` for every `s : ℝ`. -/
theorem arnold_fn8_forward_flow_countermodel (s : ℝ) :
    (∀ (G : Type) [Group G] [Finite G] (S : Set G), S.Nonempty →
        (∀ a ∈ S, ∀ b ∈ S, a * b ∈ S) → (1 : G) ∈ S ∧ ∀ g ∈ S, g⁻¹ ∈ S) ∧
      (posShiftSet.Nonempty ∧
        (∀ f ∈ posShiftSet, ∀ g ∈ posShiftSet, f * g ∈ posShiftSet) ∧
        (1 : Equiv.Perm ℤ) ∉ posShiftSet ∧
        ∃ f ∈ posShiftSet, f⁻¹ ∉ posShiftSet) ∧
      ((strictForwardFlowSet (smoothFlowHom s)).Nonempty ∧
        (∀ a ∈ strictForwardFlowSet (smoothFlowHom s),
          ∀ b ∈ strictForwardFlowSet (smoothFlowHom s),
            a * b ∈ strictForwardFlowSet (smoothFlowHom s)) ∧
        (1 : smoothDiffeomorphismSubgroup Space) ∉ strictForwardFlowSet (smoothFlowHom s) ∧
        ∀ g ∈ strictForwardFlowSet (smoothFlowHom s),
          g⁻¹ ∉ strictForwardFlowSet (smoothFlowHom s)) ∧
      ((1 : smoothDiffeomorphismSubgroup Space) ∈ forwardFlowSubmonoid (smoothFlowHom s) ∧
        (∀ a ∈ forwardFlowSubmonoid (smoothFlowHom s),
          ∀ b ∈ forwardFlowSubmonoid (smoothFlowHom s),
            a * b ∈ forwardFlowSubmonoid (smoothFlowHom s)) ∧
        ∃ g ∈ forwardFlowSubmonoid (smoothFlowHom s),
          g⁻¹ ∉ forwardFlowSubmonoid (smoothFlowHom s)) ∧
      forwardFlowSubmonoid (smoothFlowHom s) ≤
        (sdiffSubgroup (volume : Measure Space)).toSubmonoid ∧
      ((1 : smoothDiffeomorphismSubgroup Space) ∈ (smoothFlowHom s).range ∧
        ∀ g ∈ (smoothFlowHom s).range, g⁻¹ ∈ (smoothFlowHom s).range) :=
  ⟨fun _ _ _ S hne hmul => klein_fn8_finite_mul_closed_has_one_and_inv S hne hmul,
    klein_fn8_infinite_perm_countermodel,
    strictForwardFlowSet_fn8_countermodel (smoothFlowHom_injective s),
    forwardFlowSubmonoid_not_group (smoothFlowHom_injective s),
    forwardFlowSubmonoid_smoothFlowHom_le_sdiff s,
    flow_range_has_one_and_inv (smoothFlowHom s)⟩

end KleinFootnote8ContinuousFlowSeparation

/-! ## 13. `ArnoldInformationGeometry.smoothFlowHom s` Instantiations & Self-Stabilizing Volume / Helicity (R2.4) -/

section ArnoldSmoothFlowInstantiations

open scoped ENNReal Matrix
open InfoGeometry.Canonical.ArnoldBeltramiCotangentTransport
open InfoGeometry.Canonical.ArnoldBeltramiContact
open InfoGeometry.Quantum.DualFlatKreinGraph
open InfoGeometry.Quantum.MobiusRealCotangentLift

/-- Choice-free conjugation self-symmetry of any commutative-parameter homomorphism `Φ : T →* G`
(depends only on `{propext, Quot.sound}` / `{propext}`, zero `Classical.choice`). -/
theorem generic_flow_range_set_le_symmetry {T G : Type*} [CommGroup T] [Group G] (Φ : T →* G) :
    Set.range Φ ⊆ {g : G | ∀ r : T, g * Φ r * g⁻¹ = Φ r} := by
  rintro _ ⟨t, rfl⟩ r
  rw [← Φ.map_mul, ← Φ.map_inv, ← Φ.map_mul]
  congr 1
  rw [mul_comm t r, mul_assoc, mul_inv_cancel, mul_one]

/-- Any 1-parameter flow `Φ : Multiplicative ℝ →* G` lies inside its own conjugation symmetry
subgroup `flowSymmetrySubgroup Φ` (by commutativity of `Multiplicative ℝ`). -/
theorem flow_range_le_symmetrySubgroup {G : Type*} [Group G] (Φ : Multiplicative ℝ →* G) :
    Φ.range ≤ flowSymmetrySubgroup Φ := by
  rintro _ ⟨t, rfl⟩
  apply DFunLike.ext
  intro r
  exact generic_flow_range_set_le_symmetry Φ ⟨t, rfl⟩ r

/-- Any 1-parameter diffeomorphism flow generated by `X` at `t = 0` stabilizes `X`. -/
theorem flow_range_le_vectorFieldSymmetrySubgroup
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : Multiplicative ℝ →* smoothDiffeomorphismSubgroup E) (X : E → E)
    (hgen : ∀ x : E,
      HasDerivAt (fun t : ℝ => (Φ (Multiplicative.ofAdd t)).val x) (X x) 0) :
    Φ.range ≤ vectorFieldSymmetrySubgroup X :=
  (flow_range_le_symmetrySubgroup Φ).trans
    (flowSymmetrySubgroup_le_vectorFieldSymmetrySubgroup Φ X hgen)

/-- `(smoothFlowHom s).range ≤ vectorFieldSymmetrySubgroup (velocity s)` for every `s : ℝ`. -/
theorem smoothFlowHom_range_le_vectorFieldSymmetrySubgroup (s : ℝ) :
    (smoothFlowHom s).range ≤ vectorFieldSymmetrySubgroup (velocity s) :=
  flow_range_le_vectorFieldSymmetrySubgroup
    (smoothFlowHom s) (velocity s) (hasDerivAt_smoothFlowHom_zero s)

/-- Pullback invariance of the contact volume 3-form `contactVolume s` along `flow s t`
for every parameter `s t : ℝ`. -/
theorem contactVolume_flow_pullback (s t : ℝ) (x : Space) :
    (contactVolume s (flow s t x)).compContinuousLinearMap (fderiv ℝ (flow s t) x) =
      contactVolume s x := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, contactVolume_apply,
    contactVolume_apply]
  let V : Matrix (Fin 3) (Fin 3) ℝ := v
  have hmat :
      (⇑(fderiv ℝ (flow s t) x) ∘ v) = V * (flowJacobian s t x)ᵀ := by
    ext i j
    change fderiv ℝ (flow s t) x (v i) j = ∑ k : Fin 3, V i k * (flowJacobian s t x)ᵀ k j
    rw [fderiv_flow, ← flowJacobian_mulVec]
    simp [V, Matrix.mulVec, dotProduct, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose, flowJacobian_det, mul_one]

theorem smoothFlowHom_mem_contactVolumeStabilizer (s : ℝ) (t : Multiplicative ℝ) :
    smoothFlowHom s t ∈
      MulAction.stabilizer (smoothDiffeomorphismSubgroup Space) (contactVolume s) := by
  rw [mem_stabilizer_pushforwardForm_iff]
  intro x
  exact contactVolume_flow_pullback s t.toAdd x

/-- **Self-Stabilizing Volume, Contact, Cotangent, and Helicity Symmetry of `smoothFlowHom s`**:
bundles the genuine invariance laws connecting `ArnoldBeltramiFlow`, `ArnoldBeltramiContact`,
`ArnoldBeltramiVolume`, `ArnoldBeltramiCotangentTransport`, and `ArnoldInformationGeometry`. -/
theorem smoothFlowHom_self_stabilizing_volume_and_helicity (s : ℝ) :
    (smoothFlowHom s).range ≤ sdiffFlowSymmetrySubgroup s ∧
      (smoothFlowHom s).range ≤ vectorFieldSymmetrySubgroup (velocity s) ∧
      erlangenClosure (G := smoothDiffeomorphismSubgroup Space) (Measure Space)
          (Subgroup.closure (Set.range (smoothFlowHom s))) ≤
        sdiffSubgroup (volume : Measure Space) ∧
      (∀ t : Multiplicative ℝ, smoothFlowHom s t • (volume : Measure Space) = volume) ∧
      (∀ (t : Multiplicative ℝ) (c : ℝ≥0∞),
        smoothFlowHom s t • (c • (volume : Measure Space)) = c • volume) ∧
      (∀ t : Multiplicative ℝ, smoothFlowHom s t • velocity s = velocity s) ∧
      (∀ (t : ℝ) (x : Space),
        ∑ i, velocity s ((smoothFlowHom s (Multiplicative.ofAdd t)).val x) i *
          curl (velocity s) ((smoothFlowHom s (Multiplicative.ofAdd t)).val x) i = s) ∧
      (∀ (t : ℝ) (x : Space),
        (contactVolume s (flow s t x)).compContinuousLinearMap (fderiv ℝ (flow s t) x) =
          contactVolume s x) ∧
      (∀ (t : ℝ) (x : Space),
        neutralPair (physicalState s (flow s t x)) (physicalState s (flow s t x)) = s) ∧
      ((∫ x in periodicCell, ∑ i, velocity s x i * curl (velocity s) x i) =
        (2 * Real.pi) ^ 3 * s) ∧
      (s ^ 2 = 1 → ∀ (t : ℝ) (x : Space),
        (momentumForm s (flow s t x)).compContinuousLinearMap (fderiv ℝ (flow s t) x) =
            momentumForm s x ∧
          lift (tangentEquiv s t x) (physicalState s x) = physicalState s (flow s t x)) := by
  refine ⟨smoothFlowHom_range_le_sdiffFlowSymmetry s,
    smoothFlowHom_range_le_vectorFieldSymmetrySubgroup s,
    arnoldBeltrami_sdiff_erlangen_closure s,
    smoothFlowHom_fixes_volume s,
    smoothFlowHom_fixes_scaled_volume s,
    fun t => smoothFlowHom_range_le_vectorFieldSymmetrySubgroup s ⟨t, rfl⟩,
    fun t x => helicity_density_velocity s _,
    contactVolume_flow_pullback s,
    fun t x => neutralPair_physicalState s (flow s t x),
    helicity_integral_periodicCell s,
    fun hs t x => ⟨momentumForm_flow_pullback hs t x, cotangentLift_physicalState hs t x⟩⟩

end ArnoldSmoothFlowInstantiations

/-! ## 14. Smooth Vector-Field `LieRing` / `LieAlgebra ℝ`, `LieEquiv` Pushforward, & `infinitesimalSymmetryLieSubalgebra` -/

section SmoothVectorFieldLieAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem smooth_contDiff (X : smoothVectorFieldSubmodule E) : ContDiff ℝ ∞ X.1 :=
  X.property

private theorem smooth_diff (X : smoothVectorFieldSubmodule E) : Differentiable ℝ X.1 :=
  (smooth_contDiff X).differentiable (by simp)

/-- Smoothness closure of the geometric vector-field commutator `[X, Y]`. -/
theorem contDiff_vectorFieldBracket {X Y : E → E}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) :
    ContDiff ℝ ∞ (vectorFieldBracket X Y) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x))
  exact ((hY.fderiv_right (m := ∞) (by simp)).clm_apply hX).sub
    ((hX.fderiv_right (m := ∞) (by simp)).clm_apply hY)

private theorem fderiv_directional_apply {X Y : E → E}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x v : E) :
    fderiv ℝ (fun z => fderiv ℝ Y z (X z)) x v =
      fderiv ℝ Y x (fderiv ℝ X x v) + fderiv ℝ (fderiv ℝ Y) x v (X x) := by
  have hY_fderiv : HasFDerivAt (fderiv ℝ Y) (fderiv ℝ (fderiv ℝ Y) x) x :=
    ((hY.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hX_at : HasFDerivAt X (fderiv ℝ X x) x :=
    (hX.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hclm := (hY_fderiv.clm_apply hX_at).fderiv
  rw [hclm]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

/-- Fréchet derivative of `[X, Y]` expressed via first and second derivatives of `X` and `Y`. -/
theorem fderiv_vectorFieldBracket_apply {X Y : E → E}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x v : E) :
    fderiv ℝ (vectorFieldBracket X Y) x v =
      (fderiv ℝ Y x (fderiv ℝ X x v) + fderiv ℝ (fderiv ℝ Y) x v (X x)) -
        (fderiv ℝ X x (fderiv ℝ Y x v) + fderiv ℝ (fderiv ℝ X) x v (Y x)) := by
  have hf1 : DifferentiableAt ℝ (fun z => fderiv ℝ Y z (X z)) x :=
    (((hY.fderiv_right (m := ∞) (by simp)).clm_apply hX).differentiable
      (by simp)).differentiableAt
  have hf2 : DifferentiableAt ℝ (fun z => fderiv ℝ X z (Y z)) x :=
    (((hX.fderiv_right (m := ∞) (by simp)).clm_apply hY).differentiable
      (by simp)).differentiableAt
  have hsub :
      fderiv ℝ (vectorFieldBracket X Y) x =
        fderiv ℝ (fun z => fderiv ℝ Y z (X z)) x -
          fderiv ℝ (fun z => fderiv ℝ X z (Y z)) x :=
    fderiv_sub hf1 hf2
  rw [hsub, sub_apply,
    fderiv_directional_apply hX hY x v, fderiv_directional_apply hY hX x v]

/-- **Jacobi Identity** for the smooth vector-field bracket, proved constructively from
second-derivative symmetry (`ContDiffAt.isSymmSndFDerivAt`). -/
theorem vectorFieldBracket_jacobi {X Y Z : E → E}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (hZ : ContDiff ℝ ∞ Z) :
    vectorFieldBracket X (vectorFieldBracket Y Z) +
      vectorFieldBracket Y (vectorFieldBracket Z X) +
      vectorFieldBracket Z (vectorFieldBracket X Y) = 0 := by
  funext x
  have hsymmX :
      fderiv ℝ (fderiv ℝ X) x (Y x) (Z x) = fderiv ℝ (fderiv ℝ X) x (Z x) (Y x) :=
    ((hX.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Y x) (Z x)
  have hsymmY :
      fderiv ℝ (fderiv ℝ Y) x (Z x) (X x) = fderiv ℝ (fderiv ℝ Y) x (X x) (Z x) :=
    ((hY.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Z x) (X x)
  have hsymmZ :
      fderiv ℝ (fderiv ℝ Z) x (X x) (Y x) = fderiv ℝ (fderiv ℝ Z) x (Y x) (X x) :=
    ((hZ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (X x) (Y x)
  simp only [Pi.add_apply, Pi.zero_apply, vectorFieldBracket]
  rw [fderiv_vectorFieldBracket_apply hY hZ x (X x),
    fderiv_vectorFieldBracket_apply hZ hX x (Y x),
    fderiv_vectorFieldBracket_apply hX hY x (Z x),
    map_sub, map_sub, map_sub, hsymmX, hsymmY, hsymmZ]
  abel

theorem vectorFieldBracket_add_right (X Y₁ Y₂ : E → E)
    (hY₁ : Differentiable ℝ Y₁) (hY₂ : Differentiable ℝ Y₂) :
    vectorFieldBracket X (Y₁ + Y₂) = vectorFieldBracket X Y₁ + vectorFieldBracket X Y₂ := by
  rw [vectorFieldBracket_antisymm X (Y₁ + Y₂), vectorFieldBracket_add_left Y₁ Y₂ X hY₁ hY₂,
    neg_add, ← vectorFieldBracket_antisymm X Y₁, ← vectorFieldBracket_antisymm X Y₂]

theorem vectorFieldBracket_smul_right (c : ℝ) (X Y : E → E) (hY : Differentiable ℝ Y) :
    vectorFieldBracket X (c • Y) = c • vectorFieldBracket X Y := by
  rw [vectorFieldBracket_antisymm X (c • Y), vectorFieldBracket_smul_left c Y X hY,
    ← smul_neg, ← vectorFieldBracket_antisymm X Y]

instance smoothVectorFieldBracketInst :
    Bracket (smoothVectorFieldSubmodule E) (smoothVectorFieldSubmodule E) where
  bracket X Y := ⟨vectorFieldBracket X.1 Y.1, contDiff_vectorFieldBracket (smooth_contDiff X) (smooth_contDiff Y)⟩

@[simp] theorem smoothVectorField_bracket_coe (X Y : smoothVectorFieldSubmodule E) :
    (⁅X, Y⁆ : smoothVectorFieldSubmodule E).1 = vectorFieldBracket X.1 Y.1 := rfl

/-- Genuine Mathlib `LieRing` structure on `smoothVectorFieldSubmodule E`. -/
instance smoothVectorFieldLieRing : LieRing (smoothVectorFieldSubmodule E) where
  add_lie X Y Z := by
    apply Subtype.ext
    exact vectorFieldBracket_add_left X.1 Y.1 Z.1 (smooth_diff X) (smooth_diff Y)
  lie_add X Y Z := by
    apply Subtype.ext
    exact vectorFieldBracket_add_right X.1 Y.1 Z.1 (smooth_diff Y) (smooth_diff Z)
  lie_self X := by
    apply Subtype.ext
    exact vectorFieldBracket_self X.1
  leibniz_lie X Y Z := by
    apply Subtype.ext
    have hjac := vectorFieldBracket_jacobi
      (smooth_contDiff X) (smooth_contDiff Y) (smooth_contDiff Z)
    have h1 : vectorFieldBracket Z.1 (vectorFieldBracket X.1 Y.1) =
        -vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1 :=
      vectorFieldBracket_antisymm Z.1 (vectorFieldBracket X.1 Y.1)
    have h2 : vectorFieldBracket Z.1 X.1 = -vectorFieldBracket X.1 Z.1 :=
      vectorFieldBracket_antisymm Z.1 X.1
    have hXZdiff : Differentiable ℝ (vectorFieldBracket X.1 Z.1) :=
      (contDiff_vectorFieldBracket (smooth_contDiff X) (smooth_contDiff Z)).differentiable (by simp)
    have hneg :
        -vectorFieldBracket X.1 Z.1 = (-1 : ℝ) • vectorFieldBracket X.1 Z.1 :=
      (neg_one_smul ℝ (vectorFieldBracket X.1 Z.1)).symm
    have hYneg :
        vectorFieldBracket Y.1 (-vectorFieldBracket X.1 Z.1) =
          -vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1) := by
      rw [hneg, vectorFieldBracket_smul_right (-1) Y.1 _ hXZdiff, neg_one_smul]
    rw [h1, h2, hYneg] at hjac
    change vectorFieldBracket X.1 (vectorFieldBracket Y.1 Z.1) =
      vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1 +
        vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1)
    calc
      vectorFieldBracket X.1 (vectorFieldBracket Y.1 Z.1)
        = (vectorFieldBracket X.1 (vectorFieldBracket Y.1 Z.1) +
              -vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1) +
              -vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1) +
            vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1 +
            vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1) := by abel
      _ = 0 + vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1 +
            vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1) := by rw [hjac]
      _ = vectorFieldBracket (vectorFieldBracket X.1 Y.1) Z.1 +
            vectorFieldBracket Y.1 (vectorFieldBracket X.1 Z.1) := by abel

/-- Genuine Mathlib `LieAlgebra ℝ` structure on `smoothVectorFieldSubmodule E`. -/
instance smoothVectorFieldLieAlgebra : LieAlgebra ℝ (smoothVectorFieldSubmodule E) where
  lie_smul c X Y := by
    apply Subtype.ext
    exact vectorFieldBracket_smul_right c X.1 Y.1 (smooth_diff Y)

/-- Smooth pushforward preserves `ContDiff ℝ ∞`. -/
theorem contDiff_pushforwardVectorField (φ : smoothDiffeomorphismSubgroup E)
    {X : E → E} (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (φ • X) := by
  change ContDiff ℝ ∞ (fun y => fderiv ℝ (φ.val : E → E) (φ.val.symm y) (X (φ.val.symm y)))
  exact ((φ.property.1.fderiv_right (m := ∞) (by simp)).comp φ.property.2).clm_apply
    (hX.comp φ.property.2)

/-- Each `φ : smoothDiffeomorphismSubgroup E` acts as a Lie algebra automorphism on `Vect_∞(E)`. -/
def pushforwardSmoothLieEquiv (φ : smoothDiffeomorphismSubgroup E) :
    smoothVectorFieldSubmodule E ≃ₗ⁅ℝ⁆ smoothVectorFieldSubmodule E where
  toFun X := ⟨φ • X.1, contDiff_pushforwardVectorField φ (smooth_contDiff X)⟩
  invFun X := ⟨φ⁻¹ • X.1, contDiff_pushforwardVectorField φ⁻¹ (smooth_contDiff X)⟩
  map_add' X Y := by
    apply Subtype.ext
    exact pushforwardVectorField_add φ X.1 Y.1
  map_smul' c X := by
    apply Subtype.ext
    exact pushforwardVectorField_smul_real φ c X.1
  map_lie' {X Y} := by
    apply Subtype.ext
    exact pushforward_vectorFieldBracket φ X Y
  left_inv X := by
    apply Subtype.ext
    exact inv_smul_smul φ X.1
  right_inv X := by
    apply Subtype.ext
    exact smul_inv_smul φ X.1

/-- The infinitesimal centralizer `sym(X) = ker(ad_X)` upgraded to a genuine `LieSubalgebra ℝ`. -/
def infinitesimalSymmetryLieSubalgebra (X : smoothVectorFieldSubmodule E) :
    LieSubalgebra ℝ (smoothVectorFieldSubmodule E) :=
  { infinitesimalSymmetrySubmodule X with
    lie_mem' := by
      intro Y₁ Y₂ h₁ h₂
      change vectorFieldBracket (vectorFieldBracket Y₁.1 Y₂.1) X.1 = 0
      have h1' : ⁅Y₁, X⁆ = 0 := Subtype.ext h₁
      have h2' : ⁅Y₂, X⁆ = 0 := Subtype.ext h₂
      have hleib := leibniz_lie Y₁ Y₂ X
      rw [h1', h2', lie_zero, lie_zero, add_zero] at hleib
      exact congrArg Subtype.val hleib.symm }

end SmoothVectorFieldLieAlgebra

/-! ## 15. Divergence-Free `sdiffLieSubalgebra` (`𝔰𝔡𝔦𝔣𝔣`) & Killing `killingLieSubalgebra` (`𝔦𝔰𝔬𝔪`) -/

section SDiffAndKillingLieSubalgebras

private theorem pi_eq_sum_single (w : Space) :
    w = ∑ j : Fin 3, w j • Pi.single j (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three]

/-- Coordinate divergence expressed as the trace of the Fréchet derivative on `Space = Fin 3 → ℝ`. -/
theorem divergence_eq_sum_fderiv {v : Space → Space} (hv : ContDiff ℝ ∞ v) (x : Space) :
    divergence v x = ∑ i : Fin 3, fderiv ℝ v x (Pi.single i 1) i := by
  rw [divergence]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomp :
      HasFDerivAt (fun y : Space => v y i)
        ((ContinuousLinearMap.proj i).comp (fderiv ℝ v x)) x :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      (hv.differentiable (by simp) x).hasFDerivAt
  rw [coordDeriv_eq_fderiv hcomp.differentiableAt i, hcomp.fderiv]
  rfl

private theorem fderiv_divergence_apply {v : Space → Space} (hv : ContDiff ℝ ∞ v) (x u : Space) :
    fderiv ℝ (divergence v) x u =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ v) x u (Pi.single i 1) i := by
  have heq : divergence v = fun z =>
      fderiv ℝ v z (Pi.single 0 1) 0 + fderiv ℝ v z (Pi.single 1 1) 1 +
        fderiv ℝ v z (Pi.single 2 1) 2 := by
    funext z
    rw [divergence_eq_sum_fderiv hv z, Fin.sum_univ_three]
  have hd : ∀ i : Fin 3,
      HasFDerivAt (fun z => fderiv ℝ v z (Pi.single i 1) i)
        ((ContinuousLinearMap.proj i).comp
          ((fderiv ℝ (fderiv ℝ v) x).flip (Pi.single i (1 : ℝ)))) x := by
    intro i
    have h1 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
      ((hv.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable
        (by simp)).differentiableAt.hasFDerivAt
    have h2 :
        HasFDerivAt (fun z => fderiv ℝ v z (Pi.single i 1))
          ((fderiv ℝ (fderiv ℝ v) x).flip (Pi.single i (1 : ℝ))) x := by
      simpa using h1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := Space) (Pi.single i (1 : ℝ)) x)
    exact (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x h2
  have hsum := ((hd 0).fun_add (hd 1)).fun_add (hd 2)
  rw [heq, hsum.fderiv, Fin.sum_univ_three]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.flip_apply]

private theorem sum_fderiv_comp_comm (A B : Space →L[ℝ] Space) :
    (∑ i : Fin 3, B (A (Pi.single i 1)) i) = ∑ i : Fin 3, A (B (Pi.single i 1)) i := by
  calc
    (∑ i : Fin 3, B (A (Pi.single i 1)) i)
      = ∑ i : Fin 3, B (∑ j : Fin 3, A (Pi.single i 1) j • Pi.single j (1 : ℝ)) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← pi_eq_sum_single (A (Pi.single i 1))]
    _ = ∑ i : Fin 3, ∑ j : Fin 3, A (Pi.single i 1) j * B (Pi.single j 1) i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j : Fin 3, ∑ i : Fin 3, B (Pi.single j 1) i * A (Pi.single i 1) j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = ∑ j : Fin 3, A (∑ i : Fin 3, B (Pi.single j 1) i • Pi.single i (1 : ℝ)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = ∑ j : Fin 3, A (B (Pi.single j 1)) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← pi_eq_sum_single (B (Pi.single j 1))]

/-- Exact divergence formula for the Lie bracket:
`div [X, Y] = X · ∇(div Y) - Y · ∇(div X)`. -/
theorem divergence_vectorFieldBracket {X Y : Space → Space}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) (x : Space) :
    divergence (vectorFieldBracket X Y) x =
      fderiv ℝ (divergence Y) x (X x) - fderiv ℝ (divergence X) x (Y x) := by
  have hXY : ContDiff ℝ ∞ (vectorFieldBracket X Y) := contDiff_vectorFieldBracket hX hY
  rw [divergence_eq_sum_fderiv hXY x, fderiv_divergence_apply hY x (X x),
    fderiv_divergence_apply hX x (Y x)]
  simp_rw [fderiv_vectorFieldBracket_apply hX hY x]
  have hsymmX : ∀ i : Fin 3,
      fderiv ℝ (fderiv ℝ X) x (Pi.single i 1) (Y x) =
        fderiv ℝ (fderiv ℝ X) x (Y x) (Pi.single i 1) :=
    fun i => ((hX.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Y x)
  have hsymmY : ∀ i : Fin 3,
      fderiv ℝ (fderiv ℝ Y) x (Pi.single i 1) (X x) =
        fderiv ℝ (fderiv ℝ Y) x (X x) (Pi.single i 1) :=
    fun i => ((hY.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (X x)
  simp_rw [hsymmX, hsymmY, Pi.sub_apply, Pi.add_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_fderiv_comp_comm (fderiv ℝ X x) (fderiv ℝ Y x)]
  ring

/-- The Lie subalgebra `𝔰𝔡𝔦𝔣𝔣(Space)` of smooth divergence-free vector fields on `Space = Fin 3 → ℝ`. -/
def sdiffLieSubalgebra : LieSubalgebra ℝ (smoothVectorFieldSubmodule Space) where
  carrier := {X | ∀ x : Space, divergence X.1 x = 0}
  zero_mem' x := by simp [divergence, coordDeriv]
  add_mem' {X Y} hX hY x := by
    change divergence (X.1 + Y.1) x = 0
    have haddCont : ContDiff ℝ ∞ (X.1 + Y.1) := (smooth_contDiff X).add (smooth_contDiff Y)
    rw [divergence_eq_sum_fderiv haddCont x]
    have hf : fderiv ℝ (X.1 + Y.1) x = fderiv ℝ X.1 x + fderiv ℝ Y.1 x :=
      fderiv_add (smooth_diff X x) (smooth_diff Y x)
    rw [hf]
    simp only [add_apply, Pi.add_apply, Finset.sum_add_distrib]
    rw [← divergence_eq_sum_fderiv (smooth_contDiff X) x,
      ← divergence_eq_sum_fderiv (smooth_contDiff Y) x, hX x, hY x, add_zero]
  smul_mem' c X hX x := by
    change divergence (c • X.1) x = 0
    have hsmulCont : ContDiff ℝ ∞ (c • X.1) := contDiff_const.smul (smooth_contDiff X)
    rw [divergence_eq_sum_fderiv hsmulCont x]
    have hf : fderiv ℝ (c • X.1) x = c • fderiv ℝ X.1 x :=
      fderiv_const_smul (smooth_diff X x) c
    rw [hf]
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      ← divergence_eq_sum_fderiv (smooth_contDiff X) x, hX x, mul_zero]
  lie_mem' {X Y} hX hY x := by
    change divergence (vectorFieldBracket X.1 Y.1) x = 0
    rw [divergence_vectorFieldBracket (smooth_contDiff X) (smooth_contDiff Y) x]
    have hdX : divergence X.1 = 0 := funext hX
    have hdY : divergence Y.1 = 0 := funext hY
    rw [hdX, hdY]
    simp

/-- Beltrami velocity field `velocity s` promoted into `smoothVectorFieldSubmodule Space`. -/
def velocitySmooth (s : ℝ) : smoothVectorFieldSubmodule Space :=
  ⟨velocity s, contDiff_velocity s⟩

theorem velocitySmooth_mem_sdiff (s : ℝ) : velocitySmooth s ∈ sdiffLieSubalgebra :=
  fun x => divergence_velocity s x

def shearXYSmooth : smoothVectorFieldSubmodule Space :=
  ⟨shearXYField, show ContDiff ℝ ∞ shearXYField from by
    rw [shearXYField_eq_clm]; exact shearXYCLM.contDiff (n := ∞)⟩

def shearYXSmooth : smoothVectorFieldSubmodule Space :=
  ⟨shearYXField, show ContDiff ℝ ∞ shearYXField from by
    rw [shearYXField_eq_clm]; exact shearYXCLM.contDiff (n := ∞)⟩

def cartanShearSmooth : smoothVectorFieldSubmodule Space :=
  ⟨cartanShearField, show ContDiff ℝ ∞ cartanShearField from by
    rw [cartanShearField_eq_clm]; exact cartanShearCLM.contDiff (n := ∞)⟩

theorem shearXYSmooth_mem_sdiff : shearXYSmooth ∈ sdiffLieSubalgebra := by
  intro x
  rw [divergence_eq_sum_fderiv (smooth_contDiff shearXYSmooth) x]
  have hfn : shearXYSmooth.1 = (shearXYCLM : Space → Space) := shearXYField_eq_clm
  rw [hfn, Fin.sum_univ_three]
  simp [shearXYCLM]

theorem shearYXSmooth_mem_sdiff : shearYXSmooth ∈ sdiffLieSubalgebra := by
  intro x
  rw [divergence_eq_sum_fderiv (smooth_contDiff shearYXSmooth) x]
  have hfn : shearYXSmooth.1 = (shearYXCLM : Space → Space) := shearYXField_eq_clm
  rw [hfn, Fin.sum_univ_three]
  simp [shearYXCLM]

theorem cartanShearSmooth_mem_sdiff : cartanShearSmooth ∈ sdiffLieSubalgebra := by
  intro x
  rw [divergence_eq_sum_fderiv (smooth_contDiff cartanShearSmooth) x]
  have hfn : cartanShearSmooth.1 = (cartanShearCLM : Space → Space) := cartanShearField_eq_clm
  rw [hfn, Fin.sum_univ_three, fderiv_linear_space, fderiv_linear_space, fderiv_linear_space]
  simp [cartanShearCLM]

/-- Infinitesimal Euclidean Killing equation `L_X g = 0` on `Space = Fin 3 → ℝ`:
the Fréchet Jacobian `DX_x` is skew-symmetric in the standard Euclidean metric. -/
def IsKillingVectorField (X : Space → Space) : Prop :=
  ∀ (x : Space) (i j : Fin 3),
    fderiv ℝ X x (Pi.single j 1) i + fderiv ℝ X x (Pi.single i 1) j = 0

theorem isKillingVectorField_iff_dot (X : Space → Space) :
    IsKillingVectorField X ↔
      ∀ (x v w : Space),
        (∑ i : Fin 3, fderiv ℝ X x v i * w i) + (∑ i : Fin 3, v i * fderiv ℝ X x w i) = 0 := by
  constructor
  · intro hK x v w
    have hv :
        v = v 0 • Pi.single 0 (1 : ℝ) + v 1 • Pi.single 1 (1 : ℝ) + v 2 • Pi.single 2 (1 : ℝ) := by
      ext k
      fin_cases k <;> simp
    have hw :
        w = w 0 • Pi.single 0 (1 : ℝ) + w 1 • Pi.single 1 (1 : ℝ) + w 2 • Pi.single 2 (1 : ℝ) := by
      ext k
      fin_cases k <;> simp
    conv_lhs => rw [hv, hw]
    simp only [Fin.sum_univ_three, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply, Fin.ext_iff]
    norm_num
    linear_combination
      (v 0 * w 0) * hK x 0 0 + (v 1 * w 1) * hK x 1 1 + (v 2 * w 2) * hK x 2 2 +
      (v 0 * w 1 + v 1 * w 0) * hK x 1 0 + (v 0 * w 2 + v 2 * w 0) * hK x 2 0 +
      (v 1 * w 2 + v 2 * w 1) * hK x 2 1
  · intro hdot x i j
    have h := hdot x (Pi.single j 1) (Pi.single i 1)
    simp only [Fin.sum_univ_three] at h
    fin_cases i <;> fin_cases j <;> simp at h ⊢ <;> linarith

private theorem fderiv_snd_killing {X : Space → Space}
    (hX : ContDiff ℝ ∞ X) (hK : IsKillingVectorField X) (x u : Space) (i j : Fin 3) :
    fderiv ℝ (fderiv ℝ X) x u (Pi.single j 1) i +
      fderiv ℝ (fderiv ℝ X) x u (Pi.single i 1) j = 0 := by
  have h1 : HasFDerivAt (fderiv ℝ X) (fderiv ℝ (fderiv ℝ X) x) x :=
    ((hX.fderiv_right (m := (2 : ℕ∞)) (by simp)).differentiable
      (by simp)).differentiableAt.hasFDerivAt
  have hg1 :
      HasFDerivAt (fun z => fderiv ℝ X z (Pi.single j 1) i)
        ((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).comp
          ((fderiv ℝ X x).comp (0 : Space →L[ℝ] Space) +
            (fderiv ℝ (fderiv ℝ X) x).flip (Pi.single j (1 : ℝ)))) x :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      (h1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := Space) (Pi.single j (1 : ℝ) : Space) x))
  have hg2 :
      HasFDerivAt (fun z => fderiv ℝ X z (Pi.single i 1) j)
        ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).comp
          ((fderiv ℝ X x).comp (0 : Space →L[ℝ] Space) +
            (fderiv ℝ (fderiv ℝ X) x).flip (Pi.single i (1 : ℝ)))) x :=
    (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
      (h1.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (E := Space) (Pi.single i (1 : ℝ) : Space) x))
  have hzero :
      (fun z : Space => fderiv ℝ X z (Pi.single j 1) i + fderiv ℝ X z (Pi.single i 1) j) = 0 :=
    funext fun z => hK z i j
  have hsum := hg1.fun_add hg2
  rw [hzero] at hsum
  have h0 :
      fderiv ℝ (0 : Space → ℝ) x u =
        (((ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).comp
            ((fderiv ℝ X x).comp (0 : Space →L[ℝ] Space) +
              (fderiv ℝ (fderiv ℝ X) x).flip (Pi.single j (1 : ℝ)))) +
          ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).comp
            ((fderiv ℝ X x).comp (0 : Space →L[ℝ] Space) +
              (fderiv ℝ (fderiv ℝ X) x).flip (Pi.single i (1 : ℝ))))) u :=
    congrArg (fun f : Space →L[ℝ] ℝ => f u) hsum.fderiv
  simpa [add_apply, ContinuousLinearMap.comp_apply, map_zero,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.flip_apply] using h0.symm

/-- The Lie bracket of two smooth Killing vector fields is a Killing vector field. -/
theorem isKillingVectorField_vectorFieldBracket {X Y : Space → Space}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hKX : IsKillingVectorField X) (hKY : IsKillingVectorField Y) :
    IsKillingVectorField (vectorFieldBracket X Y) := by
  intro x i j
  rw [fderiv_vectorFieldBracket_apply hX hY x (Pi.single j 1),
    fderiv_vectorFieldBracket_apply hX hY x (Pi.single i 1)]
  have hsymmY1 :
      fderiv ℝ (fderiv ℝ Y) x (Pi.single j 1) (X x) =
        fderiv ℝ (fderiv ℝ Y) x (X x) (Pi.single j 1) :=
    ((hY.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (X x)
  have hsymmY2 :
      fderiv ℝ (fderiv ℝ Y) x (Pi.single i 1) (X x) =
        fderiv ℝ (fderiv ℝ Y) x (X x) (Pi.single i 1) :=
    ((hY.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (X x)
  have hsymmX1 :
      fderiv ℝ (fderiv ℝ X) x (Pi.single j 1) (Y x) =
        fderiv ℝ (fderiv ℝ X) x (Y x) (Pi.single j 1) :=
    ((hX.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Y x)
  have hsymmX2 :
      fderiv ℝ (fderiv ℝ X) x (Pi.single i 1) (Y x) =
        fderiv ℝ (fderiv ℝ X) x (Y x) (Pi.single i 1) :=
    ((hX.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Y x)
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [hsymmY1, hsymmY2, hsymmX1, hsymmX2]
  have hKY2 := fderiv_snd_killing hY hKY x (X x) i j
  have hKX2 := fderiv_snd_killing hX hKX x (Y x) i j
  have hexp :
      ∀ (A B : Space →L[ℝ] Space) (k : Fin 3),
        B (A (Pi.single k 1)) =
          ∑ m : Fin 3, A (Pi.single k 1) m • B (Pi.single m 1) := by
    intro A B k
    conv_lhs => rw [pi_eq_sum_single (A (Pi.single k 1))]
    simp [map_sum, map_smul]
  have h1 :
      fderiv ℝ Y x (fderiv ℝ X x (Pi.single j 1)) i -
          fderiv ℝ X x (fderiv ℝ Y x (Pi.single j 1)) i +
        (fderiv ℝ Y x (fderiv ℝ X x (Pi.single i 1)) j -
          fderiv ℝ X x (fderiv ℝ Y x (Pi.single i 1)) j) = 0 := by
    rw [hexp (fderiv ℝ X x) (fderiv ℝ Y x) j, hexp (fderiv ℝ Y x) (fderiv ℝ X x) j,
      hexp (fderiv ℝ X x) (fderiv ℝ Y x) i, hexp (fderiv ℝ Y x) (fderiv ℝ X x) i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hswap1 : ∀ m : Fin 3,
        fderiv ℝ X x (Pi.single j 1) m * fderiv ℝ Y x (Pi.single m 1) i =
          fderiv ℝ Y x (Pi.single i 1) m * fderiv ℝ X x (Pi.single m 1) j := by
      intro m
      have hx := eq_neg_of_add_eq_zero_left (hKX x m j)
      have hy := eq_neg_of_add_eq_zero_left (hKY x i m)
      rw [hx, hy]
      ring
    have hswap2 : ∀ m : Fin 3,
        fderiv ℝ Y x (Pi.single j 1) m * fderiv ℝ X x (Pi.single m 1) i =
          fderiv ℝ X x (Pi.single i 1) m * fderiv ℝ Y x (Pi.single m 1) j := by
      intro m
      have hy := eq_neg_of_add_eq_zero_left (hKY x m j)
      have hx := eq_neg_of_add_eq_zero_left (hKX x i m)
      rw [hy, hx]
      ring
    simp_rw [hswap1, hswap2]
    ring
  linear_combination hKY2 - hKX2 + h1

/-- The Lie subalgebra `𝔦𝔰𝔬𝔪(Space)` of smooth Euclidean Killing vector fields on `Space = Fin 3 → ℝ`. -/
def killingLieSubalgebra : LieSubalgebra ℝ (smoothVectorFieldSubmodule Space) where
  carrier := {X | IsKillingVectorField X.1}
  zero_mem' x i j := by simp
  add_mem' {X Y} hX hY x i j := by
    have hf : fderiv ℝ (X.1 + Y.1) x = fderiv ℝ X.1 x + fderiv ℝ Y.1 x :=
      fderiv_add (smooth_diff X x) (smooth_diff Y x)
    change fderiv ℝ (X.1 + Y.1) x (Pi.single j 1) i + fderiv ℝ (X.1 + Y.1) x (Pi.single i 1) j = 0
    rw [hf]
    simp only [add_apply, Pi.add_apply]
    linear_combination hX x i j + hY x i j
  smul_mem' c X hX x i j := by
    have hf : fderiv ℝ (c • X.1) x = c • fderiv ℝ X.1 x :=
      fderiv_const_smul (smooth_diff X x) c
    change fderiv ℝ (c • X.1) x (Pi.single j 1) i + fderiv ℝ (c • X.1) x (Pi.single i 1) j = 0
    rw [hf]
    simp only [smul_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination c * hX x i j
  lie_mem' {X Y} hX hY :=
    isKillingVectorField_vectorFieldBracket (smooth_contDiff X) (smooth_contDiff Y) hX hY

/-- Rotational Killing generator `-x₁ ∂₀ + x₀ ∂₁` on `Space = Fin 3 → ℝ`. -/
def rotXYField : Space → Space := fun x => ![-x 1, x 0, 0]

def rotXYCLM : Space →L[ℝ] Space :=
  (ContinuousLinearMap.proj 0 : Space →L[ℝ] ℝ).smulRight ![0, 1, 0] -
    (ContinuousLinearMap.proj 1 : Space →L[ℝ] ℝ).smulRight ![1, 0, 0]

theorem rotXYField_eq_clm : rotXYField = (rotXYCLM : Space → Space) := by
  ext x i
  fin_cases i <;> simp [rotXYField, rotXYCLM]

def rotXYSmooth : smoothVectorFieldSubmodule Space :=
  ⟨rotXYField, show ContDiff ℝ ∞ rotXYField from by
    rw [rotXYField_eq_clm]; exact rotXYCLM.contDiff (n := ∞)⟩

theorem rotXYSmooth_mem_killing : rotXYSmooth ∈ killingLieSubalgebra := by
  intro x i j
  have hfn : rotXYSmooth.1 = (rotXYCLM : Space → Space) := rotXYField_eq_clm
  change fderiv ℝ rotXYSmooth.1 x (Pi.single j 1) i +
    fderiv ℝ rotXYSmooth.1 x (Pi.single i 1) j = 0
  rw [hfn, fderiv_linear_space, fderiv_linear_space]
  fin_cases i <;> fin_cases j <;> simp [rotXYCLM]

theorem rotXYSmooth_ne_zero : rotXYSmooth ≠ 0 := by
  intro h0
  have h := congrFun (congrArg Subtype.val h0) ![1, 0, 0]
  have h1 := congrFun h 1
  norm_num [rotXYSmooth, rotXYField] at h1

/-- **Infinitesimal Erlangen Subordination**: every Killing vector field on `Space` is
divergence-free (`𝔦𝔰𝔬𝔪(Space) ≤ 𝔰𝔡𝔦𝔣𝔣(Space)`). -/
theorem killingLieSubalgebra_le_sdiffLieSubalgebra :
    killingLieSubalgebra ≤ sdiffLieSubalgebra := by
  intro X hX x
  rw [divergence_eq_sum_fderiv (smooth_contDiff X) x, Fin.sum_univ_three]
  have h0 : fderiv ℝ X.1 x (Pi.single 0 1) 0 = 0 := by linarith [hX x 0 0]
  have h1 : fderiv ℝ X.1 x (Pi.single 1 1) 1 = 0 := by linarith [hX x 1 1]
  have h2 : fderiv ℝ X.1 x (Pi.single 2 1) 2 = 0 := by linarith [hX x 2 2]
  rw [h0, h1, h2]
  ring

/-- **Strict Infinitesimal Subordination** `𝔦𝔰𝔬𝔪(Space) < 𝔰𝔡𝔦𝔣𝔣(Space)`, witnessed by
the volume-preserving shear `shearXYSmooth` (which fails the Killing equation). -/
theorem killingLieSubalgebra_lt_sdiffLieSubalgebra :
    killingLieSubalgebra < sdiffLieSubalgebra := by
  rw [lt_iff_le_and_ne]
  refine ⟨killingLieSubalgebra_le_sdiffLieSubalgebra, ?_⟩
  intro heq
  have hmem : shearXYSmooth ∈ killingLieSubalgebra := by
    rw [heq]
    exact shearXYSmooth_mem_sdiff
  have h01 := hmem 0 0 1
  have hfn : shearXYSmooth.1 = (shearXYCLM : Space → Space) := shearXYField_eq_clm
  change fderiv ℝ shearXYSmooth.1 0 (Pi.single 1 1) 0 +
    fderiv ℝ shearXYSmooth.1 0 (Pi.single 0 1) 1 = 0 at h01
  rw [hfn, fderiv_linear_space, fderiv_linear_space] at h01
  simp [shearXYCLM] at h01

end SDiffAndKillingLieSubalgebras

/-! ## 16. Infinitesimal Flow-Differentiation Lie-Derivative Bridge (`d/dt|_{t=0} (Φ_t • Y) = [Y, vₛ]`) -/

section FlowPushforwardLieDerivative

/-- Exact Fréchet derivative of `velocity s` on `Space = Fin 3 → ℝ`. -/
theorem hasFDerivAt_velocity (s : ℝ) (x : Space) :
    HasFDerivAt (velocity s)
      (ContinuousLinearMap.pi
        (![(-Real.sin (x 2)) • (ContinuousLinearMap.proj 2 : Space →L[ℝ] ℝ),
          (-s * Real.cos (x 2)) • (ContinuousLinearMap.proj 2 : Space →L[ℝ] ℝ),
          (0 : Space →L[ℝ] ℝ)] : Fin 3 → (Space →L[ℝ] ℝ))) x := by
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y : Space => Real.cos (y 2))
      ((-Real.sin (x 2)) • (ContinuousLinearMap.proj 2 : Space →L[ℝ] ℝ)) x
    convert (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).cos using 1
  · change HasFDerivAt (fun y : Space => -s * Real.sin (y 2))
      ((-s * Real.cos (x 2)) • (ContinuousLinearMap.proj 2 : Space →L[ℝ] ℝ)) x
    convert ((hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x).sin.const_mul (-s)) using 1
    ext v
    simp
    ring
  · change HasFDerivAt (fun _ : Space => (0 : ℝ)) (0 : Space →L[ℝ] ℝ) x
    exact hasFDerivAt_const (𝕜 := ℝ) (E := Space) (0 : ℝ) x

theorem fderiv_velocity (s : ℝ) (x v : Space) :
    fderiv ℝ (velocity s) x v =
      ![-Real.sin (x 2) * v 2, -s * Real.cos (x 2) * v 2, 0] := by
  rw [(hasFDerivAt_velocity s x).fderiv]
  ext i
  fin_cases i <;> simp

theorem flowDerivative_comp_neg_eq_add_smul (s t : ℝ) (y : Space) :
    flowDerivative s t (flow s (-t) y) =
      ContinuousLinearMap.id ℝ Space + t • fderiv ℝ (velocity s) y := by
  ext v i
  have hcomp :
      flowDerivative s t (flow s (-t) y) v i =
        ![v 0 - t * Real.sin (y 2) * v 2,
          v 1 - s * t * Real.cos (y 2) * v 2, v 2] i := by
    rw [flowDerivative_apply]
    rfl
  rw [hcomp]
  simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply, fderiv_velocity]
  fin_cases i <;> simp <;> ring

/-- **Infinitesimal Lie-Derivative Flow Law**: differentiating the Beltrami flow pushforward
`t ↦ smoothFlowHom s t • Y` at `t = 0` equals the vector-field Lie bracket `[Y, velocity s]`. -/
theorem hasDerivAt_smoothFlowHom_pushforward_zero (s : ℝ)
    (Y : smoothVectorFieldSubmodule Space) (y : Space) :
    HasDerivAt (fun t : ℝ => (smoothFlowHom s (Multiplicative.ofAdd t) • Y.1) y)
      (vectorFieldBracket Y.1 (velocity s) y) 0 := by
  have hfun :
      (fun t : ℝ => (smoothFlowHom s (Multiplicative.ofAdd t) • Y.1) y) =
        fun t : ℝ =>
          (ContinuousLinearMap.id ℝ Space + t • fderiv ℝ (velocity s) y) (Y.1 (flow s (-t) y)) := by
    funext t
    rw [pushforwardVectorField_smul_eq]
    have hφcoe : ((smoothFlowHom s (Multiplicative.ofAdd t)).val : Space → Space) = flow s t := rfl
    have hsymm : (smoothFlowHom s (Multiplicative.ofAdd t)).val.symm y = flow s (-t) y := rfl
    rw [hsymm, hφcoe, fderiv_flow, flowDerivative_comp_neg_eq_add_smul]
  rw [hfun]
  have hclm :
      HasDerivAt (fun t : ℝ => ContinuousLinearMap.id ℝ Space + t • fderiv ℝ (velocity s) y)
        (fderiv ℝ (velocity s) y) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => t • fderiv ℝ (velocity s) y) (fderiv ℝ (velocity s) y) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ (velocity s) y)
    simpa using (hasDerivAt_const (0 : ℝ) (ContinuousLinearMap.id ℝ Space)).fun_add hlin
  have hflow_zero : flow s 0 y = y := by
    ext i
    fin_cases i <;> simp [flow]
  have hflow0 : HasDerivAt (fun r : ℝ => flow s r y) (velocity s y) (-(0 : ℝ)) := by
    have h := hasDerivAt_flow s (0 : ℝ) y
    rw [hflow_zero] at h
    simpa using h
  have hneg0 : HasDerivAt (fun t : ℝ => -t) (-1) (0 : ℝ) := (hasDerivAt_id (0 : ℝ)).neg
  have hnegflow : HasDerivAt (fun t : ℝ => flow s (-t) y) (-velocity s y) (0 : ℝ) := by
    have hc := hflow0.scomp (0 : ℝ) hneg0
    simpa [Function.comp_def] using hc
  have hY_at : HasFDerivAt Y.1 (fderiv ℝ Y.1 y) (flow s (-(0 : ℝ)) y) := by
    rw [neg_zero, hflow_zero]
    exact ((smooth_diff Y) y).hasFDerivAt
  have hYarg :
      HasDerivAt (fun t : ℝ => Y.1 (flow s (-t) y)) (-(fderiv ℝ Y.1 y (velocity s y))) (0 : ℝ) := by
    have hc := hY_at.comp_hasDerivAt (0 : ℝ) hnegflow
    simpa [Function.comp_def, map_neg] using hc
  have hprod := hclm.clm_apply hYarg
  have hneg_zero : flow s (-0) y = y := by
    rw [neg_zero]
    exact hflow_zero
  rw [hneg_zero] at hprod
  convert hprod using 1
  simp [vectorFieldBracket, sub_eq_add_neg]

/-- Any `smoothFlowHom s`-invariant smooth vector field lies in the infinitesimal Lie
centralizer `infinitesimalSymmetryLieSubalgebra (velocitySmooth s)`. -/
theorem mem_infinitesimalSymmetry_of_smoothFlowHom_invariant (s : ℝ)
    (Y : smoothVectorFieldSubmodule Space)
    (hinv : ∀ t : Multiplicative ℝ, smoothFlowHom s t • Y.1 = Y.1) :
    Y ∈ infinitesimalSymmetryLieSubalgebra (velocitySmooth s) := by
  change vectorFieldBracket Y.1 (velocity s) = 0
  funext y
  have hconst : (fun t : ℝ => (smoothFlowHom s (Multiplicative.ofAdd t) • Y.1) y) = fun _ => Y.1 y := by
    funext t
    rw [hinv (Multiplicative.ofAdd t)]
  have h1 := hasDerivAt_smoothFlowHom_pushforward_zero s Y y
  rw [hconst] at h1
  exact h1.unique (hasDerivAt_const (0 : ℝ) (Y.1 y))

end FlowPushforwardLieDerivative

/-! ## 17. Direct Unification with `SouriauCoadjointOrbitBridge` & `SDiff` Coadjoint Orbits -/

section SouriauCoadjointSDiffBridge

open InfoGeometry.Canonical.ArnoldBeltramiContact
open InfoGeometry.Canonical.SouriauCoadjointOrbitBridge
open SouriauKKS

section GeneralCoadjointGroupAction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coadjoint group action of `smoothDiffeomorphismSubgroup E` on the dual of smooth vector fields
`(φ • μ)(X) := μ(φ⁻¹ • X)`. -/
instance coadjointDualAction :
    MulAction (smoothDiffeomorphismSubgroup E) (Module.Dual ℝ (smoothVectorFieldSubmodule E)) where
  smul φ μ := μ.comp (pushforwardSmoothLieEquiv φ⁻¹).toLinearMap
  one_smul μ := by
    ext X
    change μ ((pushforwardSmoothLieEquiv (1 : smoothDiffeomorphismSubgroup E)⁻¹) X) = μ X
    have hid :
        (pushforwardSmoothLieEquiv (1 : smoothDiffeomorphismSubgroup E)⁻¹) X = X := by
      apply Subtype.ext
      change ((1 : smoothDiffeomorphismSubgroup E)⁻¹ • X.1) = X.1
      rw [inv_one, one_smul]
    rw [hid]
  mul_smul φ ψ μ := by
    ext X
    change μ (pushforwardSmoothLieEquiv (φ * ψ)⁻¹ X) =
      μ (pushforwardSmoothLieEquiv ψ⁻¹ (pushforwardSmoothLieEquiv φ⁻¹ X))
    have hcomp :
        pushforwardSmoothLieEquiv (φ * ψ)⁻¹ X =
          pushforwardSmoothLieEquiv ψ⁻¹ (pushforwardSmoothLieEquiv φ⁻¹ X) := by
      apply Subtype.ext
      change ((φ * ψ)⁻¹ • X.1) = ψ⁻¹ • (φ⁻¹ • X.1)
      rw [mul_inv_rev, mul_smul]
    rw [hcomp]

/-- Exact coadjoint orbit equivalence `𝒪_{Diff}(μ) ≃ Diff(E) ⧸ Stab_{Diff}(μ)`. -/
def coadjointDualOrbitEquivQuotient
    (μ : Module.Dual ℝ (smoothVectorFieldSubmodule E)) :
    MulAction.orbit (smoothDiffeomorphismSubgroup E) μ ≃
      smoothDiffeomorphismSubgroup E ⧸
        MulAction.stabilizer (smoothDiffeomorphismSubgroup E) μ :=
  MulAction.orbitEquivQuotientStabilizer (smoothDiffeomorphismSubgroup E) μ

end GeneralCoadjointGroupAction

/-- Restriction of the form action to `sdiffSubgroup (volume : Measure Space)` gives
Arnold's coadjoint orbit quotient `𝒪_{SDiff}(αₛ) ≃ SDiff ⧸ (Cont(αₛ) ∩ SDiff)`. -/
def sdiffContactOrbitEquivQuotient (s : ℝ) :
    MulAction.orbit (sdiffSubgroup (volume : Measure Space)) (momentumForm s) ≃
      sdiffSubgroup (volume : Measure Space) ⧸
        MulAction.stabilizer (sdiffSubgroup (volume : Measure Space)) (momentumForm s) :=
  MulAction.orbitEquivQuotientStabilizer (sdiffSubgroup (volume : Measure Space)) (momentumForm s)

theorem sdiff_stabilizer_momentumForm_eq (s : ℝ) :
    MulAction.stabilizer (sdiffSubgroup (volume : Measure Space)) (momentumForm s) =
      (strictContactSubgroup (momentumForm s)).subgroupOf
        (sdiffSubgroup (volume : Measure Space)) := by
  ext φ
  rfl

/-- Concrete elements inside `sdiffLieSubalgebra`. -/
def velocitySdiff (s : ℝ) : sdiffLieSubalgebra :=
  ⟨velocitySmooth s, velocitySmooth_mem_sdiff s⟩

def shearXYSdiff : sdiffLieSubalgebra :=
  ⟨shearXYSmooth, shearXYSmooth_mem_sdiff⟩

def shearYXSdiff : sdiffLieSubalgebra :=
  ⟨shearYXSmooth, shearYXSmooth_mem_sdiff⟩

def cartanShearSdiff : sdiffLieSubalgebra :=
  ⟨cartanShearSmooth, cartanShearSmooth_mem_sdiff⟩

/-- Pointwise Beltrami momentum covector `Y ↦ ⟨vₛ(x), Y(x)⟩` as an element of `(𝔰𝔡𝔦𝔣𝔣(Space))*`. -/
def beltramiPointDual (s : ℝ) (x : Space) : Module.Dual ℝ sdiffLieSubalgebra where
  toFun Y := ∑ i : Fin 3, velocity s x i * Y.1.1 x i
  map_add' Y₁ Y₂ := by
    change (∑ i : Fin 3, velocity s x i * (Y₁.1.1 x i + Y₂.1.1 x i)) =
      (∑ i : Fin 3, velocity s x i * Y₁.1.1 x i) + (∑ i : Fin 3, velocity s x i * Y₂.1.1 x i)
    simp only [mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    change (∑ i : Fin 3, velocity s x i * (c * Y.1.1 x i)) =
      c * ∑ i : Fin 3, velocity s x i * Y.1.1 x i
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- Compatibility with `ArnoldBeltramiContact.momentumForm s`. -/
theorem beltramiPointDual_eq_momentumForm (s : ℝ) (x : Space) (Y : sdiffLieSubalgebra) :
    beltramiPointDual s x Y = momentumForm s x ![Y.1.1 x] := by
  rw [momentumForm_apply, momentumCLM_apply]
  change (∑ i : Fin 3, velocity s x i * Y.1.1 x i) =
    Real.cos (x 2) * Y.1.1 x 0 - s * Real.sin (x 2) * Y.1.1 x 1
  rw [Fin.sum_univ_three]
  simp [velocity]
  ring

/-- Pointwise Euclidean kinetic Fisher metric on `sdiffLieSubalgebra`: `(X, Y) ↦ ⟨X(x), Y(x)⟩`. -/
def sdiffKineticMetric (x : Space) :
    sdiffLieSubalgebra →ₗ[ℝ] sdiffLieSubalgebra →ₗ[ℝ] ℝ where
  toFun X :=
    { toFun := fun Y => ∑ i : Fin 3, X.1.1 x i * Y.1.1 x i
      map_add' := fun Y₁ Y₂ => by
        change (∑ i : Fin 3, X.1.1 x i * (Y₁.1.1 x i + Y₂.1.1 x i)) =
          (∑ i : Fin 3, X.1.1 x i * Y₁.1.1 x i) + (∑ i : Fin 3, X.1.1 x i * Y₂.1.1 x i)
        simp only [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c Y => by
        change (∑ i : Fin 3, X.1.1 x i * (c * Y.1.1 x i)) =
          c * ∑ i : Fin 3, X.1.1 x i * Y.1.1 x i
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring }
  map_add' X₁ X₂ := by
    ext Y
    change (∑ i : Fin 3, (X₁.1.1 x i + X₂.1.1 x i) * Y.1.1 x i) =
      (∑ i : Fin 3, X₁.1.1 x i * Y.1.1 x i) + (∑ i : Fin 3, X₂.1.1 x i * Y.1.1 x i)
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext Y
    change (∑ i : Fin 3, (c * X.1.1 x i) * Y.1.1 x i) =
      c * ∑ i : Fin 3, X.1.1 x i * Y.1.1 x i
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem sdiffKineticMetric_symm (x : Space) (X Y : sdiffLieSubalgebra) :
    sdiffKineticMetric x X Y = sdiffKineticMetric x Y X := by
  dsimp [sdiffKineticMetric]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem sdiffKineticMetric_nonneg (x : Space) (X : sdiffLieSubalgebra) :
    0 ≤ sdiffKineticMetric x X X := by
  dsimp [sdiffKineticMetric]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- KKS symplectic 2-form on `𝔰𝔡𝔦𝔣𝔣(Space)` agrees with negated Souriau coadjoint action. -/
theorem sdiff_kksForm_eq_neg_coadjointAction
    (μ : Module.Dual ℝ sdiffLieSubalgebra) (X Y : sdiffLieSubalgebra) :
    kksForm μ X Y = -coadjointAction X μ Y :=
  kksForm_eq_neg_coadjointAction μ X Y

/-- Coadjoint Jacobi closure `dω_KKS = 0` on `𝔰𝔡𝔦𝔣𝔣(Space)`. -/
theorem sdiff_kks_coadjoint_jacobi_closure
    (μ : Module.Dual ℝ sdiffLieSubalgebra) (X Y Z : sdiffLieSubalgebra) :
    kksForm μ X ⁅Y, Z⁆ + kksForm μ Y ⁅Z, X⁆ + kksForm μ Z ⁅X, Y⁆ = 0 :=
  kks_coadjoint_jacobi_closure μ X Y Z

/-- **Nontrivial Beltrami KKS Witness on `𝔰𝔡𝔦𝔣𝔣(Space)`**: at `x = ![1, 0, 0]`,
`ω_KKS(beltramiPointDual 1 x)(shearXYSdiff, shearYXSdiff) = -1 ≠ 0`. -/
theorem sdiff_kksForm_beltrami_nontrivial :
    kksForm (beltramiPointDual 1 ![1, 0, 0]) shearXYSdiff shearYXSdiff = -1 ∧
      kksForm (beltramiPointDual 1 ![1, 0, 0]) shearXYSdiff shearYXSdiff ≠ 0 := by
  have hbr : vectorFieldBracket shearXYSdiff.1.1 shearYXSdiff.1.1 = cartanShearField :=
    shear_sl2_lie_bracket_closure.1
  have hval : kksForm (beltramiPointDual 1 ![1, 0, 0]) shearXYSdiff shearYXSdiff = -1 := by
    dsimp [kksForm, beltramiPointDual]
    rw [hbr, Fin.sum_univ_three]
    simp [velocity, cartanShearField]
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Souriau Quantum Geometric Tensor norm-squared law instantiated on `sdiffLieSubalgebra`. -/
theorem sdiff_souriauQGT_normSq (s : ℝ) (x : Space) (X Y : sdiffLieSubalgebra) :
    Complex.normSq (souriauQGT (sdiffKineticMetric x) (beltramiPointDual s x) X Y) =
      (sdiffKineticMetric x X Y) ^ 2 +
        (1 / 4 : ℝ) * (kksForm (beltramiPointDual s x) X Y) ^ 2 :=
  souriauQGT_normSq (sdiffKineticMetric x) (beltramiPointDual s x) X Y

/-- Souriau–Onsager–Casimir entropy production and reciprocity instantiated on `sdiffLieSubalgebra`. -/
theorem sdiff_souriauOnsagerSystem_reciprocity (s : ℝ) (x : Space) (X Y : sdiffLieSubalgebra) :
    (souriauOnsagerSystem (sdiffKineticMetric x) (beltramiPointDual s x)
        (sdiffKineticMetric_symm x) (sdiffKineticMetric_nonneg x)).totalGenerator X X =
      sdiffKineticMetric x X X ∧
      (1 / 2 : ℝ) *
        ((souriauOnsagerSystem (sdiffKineticMetric x) (beltramiPointDual s x)
            (sdiffKineticMetric_symm x) (sdiffKineticMetric_nonneg x)).totalGenerator X Y -
          (souriauOnsagerSystem (sdiffKineticMetric x) (beltramiPointDual s x)
            (sdiffKineticMetric_symm x) (sdiffKineticMetric_nonneg x)).totalGenerator Y X) =
        kksForm (beltramiPointDual s x) X Y :=
  ⟨(souriauOnsagerSystem_entropy_production (sdiffKineticMetric x) (beltramiPointDual s x)
      (sdiffKineticMetric_symm x) (sdiffKineticMetric_nonneg x) X).1,
    (souriauOnsagerSystem_reciprocity (sdiffKineticMetric x) (beltramiPointDual s x)
      (sdiffKineticMetric_symm x) (sdiffKineticMetric_nonneg x) X Y).2⟩

/-- Infinitesimal symmetries of the Beltrami velocity `velocitySmooth s` lie in the KKS nullspace
of `velocitySdiff s` and annihilate `coadjointAction (velocitySdiff s) μ`. -/
theorem sdiff_coadjoint_vanish_of_mem_infinitesimalSymmetry (s : ℝ) (Y : sdiffLieSubalgebra)
    (hY : Y.1 ∈ infinitesimalSymmetryLieSubalgebra (velocitySmooth s))
    (μ : Module.Dual ℝ sdiffLieSubalgebra) :
    kksForm μ (velocitySdiff s) Y = 0 ∧ coadjointAction (velocitySdiff s) μ Y = 0 := by
  have hbr : ⁅velocitySdiff s, Y⁆ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    change vectorFieldBracket (velocity s) Y.1.1 = 0
    rw [vectorFieldBracket_antisymm (velocity s) Y.1.1]
    have hYX : vectorFieldBracket Y.1.1 (velocity s) = 0 := hY
    rw [hYX, neg_zero]
  have hkks : kksForm μ (velocitySdiff s) Y = 0 := by
    dsimp [kksForm]
    rw [hbr, map_zero]
  have hcoad : coadjointAction (velocitySdiff s) μ Y = 0 := by
    rw [coadjointAction_apply, hbr, map_zero, neg_zero]
  exact ⟨hkks, hcoad⟩

end SouriauCoadjointSDiffBridge

/-! ## Observable pullback as an operator Erlangen system

The action on observables is pullback by the inverse diffeomorphism.  This inverse is essential:
it turns the contravariant pullback operation into the covariant monoid action required by
`OperatorErlangenSystem`. -/

section ObservablePullbackErlangen

open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

/-- Pullback along a homeomorphism, as an algebra equivalence of real-valued observables. -/
def observablePullbackAlgEquiv (g : Space ≃ₜ Space) :
    (Space → ℝ) ≃ₐ[ℝ] (Space → ℝ) :=
  AlgEquiv.piCongrLeft' ℝ (fun _ : Space => ℝ) g

@[simp]
theorem observablePullbackAlgEquiv_apply (g : Space ≃ₜ Space) (f : Space → ℝ) (x : Space) :
    observablePullbackAlgEquiv g f x = f (g.symm x) := rfl

/-- Pullbacks compose covariantly after using the inverse in the definition. -/
theorem observablePullbackAlgEquiv_mul (g h : Space ≃ₜ Space) :
    observablePullbackAlgEquiv (g * h) =
      (observablePullbackAlgEquiv h).trans (observablePullbackAlgEquiv g) := by
  ext f x
  rfl

/-- Pullback along a monoid representation by homeomorphisms gives a genuine
`OperatorErlangenSystem` on the pointwise real observable algebra. -/
def homeomorphismObservableErlangenSystem {S : Type*} [Monoid S]
    (ρ : S →* (Space ≃ₜ Space)) :
    OperatorErlangenSystem ℝ (Space → ℝ) S where
  act s := (observablePullbackAlgEquiv (ρ s)).toAlgHom
  act_one f := by
    change observablePullbackAlgEquiv (ρ 1) f = f
    rw [ρ.map_one]
    ext x
    rfl
  act_mul s t f := by
    change observablePullbackAlgEquiv (ρ (s * t)) f =
      observablePullbackAlgEquiv (ρ s) (observablePullbackAlgEquiv (ρ t) f)
    rw [ρ.map_mul]
    ext x
    rfl

/-- The full smooth-diffeomorphism group acts on observables by inverse pullback. -/
def smoothDiffeomorphismObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (smoothDiffeomorphismSubgroup Space) :=
  homeomorphismObservableErlangenSystem
    (smoothDiffeomorphismSubgroup Space).subtype

/-- The volume-preserving subgroup inherits the observable pullback action. -/
def sdiffObservableErlangenSystem :
    OperatorErlangenSystem ℝ (Space → ℝ) (sdiffSubgroup (volume : Measure Space)) :=
  homeomorphismObservableErlangenSystem
    ((smoothDiffeomorphismSubgroup Space).subtype.comp
      (sdiffSubgroup (volume : Measure Space)).subtype)

/-- Klein's forward-flow submonoid acts by pullback on the same observable algebra. -/
def forwardFlowObservableErlangenSystem (s : ℝ) :
    OperatorErlangenSystem ℝ (Space → ℝ)
      (forwardFlowSubmonoid (smoothFlowHom s)) :=
  homeomorphismObservableErlangenSystem
    ((smoothDiffeomorphismSubgroup Space).subtype.comp
      (forwardFlowSubmonoid (smoothFlowHom s)).subtype)

@[simp]
theorem smoothDiffeomorphismObservableErlangenSystem_act_apply
    (g : smoothDiffeomorphismSubgroup Space) (f : Space → ℝ) (x : Space) :
    smoothDiffeomorphismObservableErlangenSystem.act g f x = f (g.val.symm x) := rfl

@[simp]
theorem sdiffObservableErlangenSystem_act_apply
    (g : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) (x : Space) :
    sdiffObservableErlangenSystem.act g f x = f (g.1.val.symm x) := rfl

@[simp]
theorem forwardFlowObservableErlangenSystem_act_apply (s : ℝ)
    (g : forwardFlowSubmonoid (smoothFlowHom s)) (f : Space → ℝ) (x : Space) :
    (forwardFlowObservableErlangenSystem s).act g f x = f (g.1.val.symm x) := rfl

/-- The `SDiff(Space, volume)` observable action preserves the integrable-function domain.
This records the measure-theoretic content of the action on its natural `L¹` domain. -/
theorem sdiffObservableErlangenSystem_integrable_iff
    (g : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) :
    Integrable (sdiffObservableErlangenSystem.act g f) (volume : Measure Space) ↔
      Integrable f (volume : Measure Space) := by
  change Integrable (fun x => f (g.1.val.symm x)) (volume : Measure Space) ↔
    Integrable f (volume : Measure Space)
  have hmem : g.1.val ∈ smoothVolumePreservingSubgroup (volume : Measure Space) := g.2
  have hMP : MeasurePreserving (g.1.val : Space → Space)
      (volume : Measure Space) (volume : Measure Space) := hmem.2.2
  have hInv := MeasurePreserving.symm g.1.val.toMeasurableEquiv hMP
  exact hInv.integrable_comp_emb g.1.val.symm.measurableEmbedding

/-- The same volume-preserving observable action leaves the Lebesgue integral unchanged.
This is an invariant linear readout on integrable observables, not a normalized state on the
infinite-volume function algebra. -/
theorem sdiffObservableErlangenSystem_integral_eq
    (g : sdiffSubgroup (volume : Measure Space)) (f : Space → ℝ) :
    ∫ x, sdiffObservableErlangenSystem.act g f x ∂(volume : Measure Space) =
      ∫ x, f x ∂(volume : Measure Space) := by
  change (∫ x, f (g.1.val.symm x) ∂(volume : Measure Space)) =
    ∫ x, f x ∂(volume : Measure Space)
  have hmem : g.1.val ∈ smoothVolumePreservingSubgroup (volume : Measure Space) := g.2
  have hMP : MeasurePreserving (g.1.val : Space → Space)
      (volume : Measure Space) (volume : Measure Space) := hmem.2.2
  have hInv := MeasurePreserving.symm g.1.val.toMeasurableEquiv hMP
  exact hInv.integral_comp' f

end ObservablePullbackErlangen

end InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure
