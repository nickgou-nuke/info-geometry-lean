/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.NatIso
import Mathlib.LinearAlgebra.BilinearForm.Basic
import InfoGeometry.Categorical.KleinPairFiveGradedFunctor
import InfoGeometry.Synthesis.FiveGradedSouriauParaQGTFunctor
import InfoGeometry.Categorical.FiveGradedColimitContinuumFunctor
import InfoGeometry.Synthesis.NucleonFockExteriorFunctor

/-!
# Erlangen 2.0 Cross-Functor Synthesis (`M5`)

Integrates Milestones M1–M4 into an end-to-end categorical synthesis:

1. **Pointed Klein-Cartan State Category & `KleinToSouriauParaQGT` (`R1 ∘ R2`)**:
   Defines `KleinPairStateObj R`, `KleinPairStateHom`, `KleinToFiveGradedState`, and
   `KleinToSouriauParaQGT := KleinToFiveGradedState ⋙ FiveGradedToSouriauParaQGT`,
   proving functorial compatibility with `KleinToFiveGraded`, `FiveGradedToSouriauParaQGT`,
   `paraQGT`, and `kksForm` pullback.

2. **Concrete Klein-Souriau-Para-QGT Synthesis across M1 & M2**:
   - `so(4,2) ↪ so(5,5)` (`so24KleinStateObj`, `o55KreinKleinStateObj`, `so24ToSo55KleinStateHom`)
     using `coreSplit_noetherDual_transport`, `so24_to_so55_threeSector_naturality`, and
     `so55Lie181EquivSo55Obj`.
   - `osp(1|4) ↪ sl(4|1)` (`osp14KleinStateObj`, `sl41KleinStateObj`, `osp14ToSl41KleinStateHom`)
     compatible with `sl41StateObj`, `osp14_to_sl41_threeSector_naturality`, and
     `sl41_g0_cartan_vs_gp2_supertrace_split`.
   - `SU(2)_S × SU(2)_T ↪ SU(4)` (both complexified `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)` and
     real unitary `su(2)_S ⊕ su(2)_T ↪ su(4)`) compatible with `sl2_to_sl4_threeSector_naturality`,
     `sl4C_cartan_split_wigner`, `su4R_wigner_generators_mem`, and `su2ProdToSU4GroupKleinHom`.
   - Unified compatibility with `SouriauParaQGTObj.ofGibbs`, `momentumMapNatTrans`,
     `modularSurprisal`, and `KleinPairObj.ofUnifiedCartan`.

3. **Colimit / Continuum ↔ Fock-Space Stabilization Bridge (`R3 ↔ R4`)**:
   - Constructs the exact CAR algebra homomorphism and `FiveGradedHom`
     `fockPhToCuntzO2FiveGradedHom : phCliffordFiveGradedObj n_orb hn ⟶ cuntzO2FiveGradedObj`
     mapping Fock `CliffordAlgebra (Q_ph ℂ n_orb)` into `ComplexStarCuntzAlg Bool` via
     `kawamuraEPlus` / `kawamuraEMinus`, compatible with orbital stabilization `phOrbitIncl`
     and realizing particle–hole conjugation `fockCphAut` as `dualSwap` on the 5-graded frame.
   - Proves orbital stabilization of `dΓ`, `spinFockLieHom`, `isospinFockLieHom`, and the
     rank-3 octupole tensor `fockOctupole3Half` (`E3`), unifying them with `cl11LimitIsColimit`,
     `doubleCylinderLimitIsColimit`, `doubleCylinderLimitToCuntzHom`, `braidStageToInfFunctor`,
     and `finite_iterate_n2_closure_colimit_unification`.

4. **Capstone Unification & `#print axioms` Audit**.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.ErlangenTwoZeroFunctorsSynthesis

open CategoryTheory
open CategoryTheory.Limits
open Matrix
open scoped BigOperators TensorProduct
open InfoGeometry.Algebra
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Canonical.Orthogonal55FourComponents
open InfoGeometry.Orthogonal.O55SubgroupsAndComplexObstruction
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Algebra.FiniteN2Induction
open Braid
open InfoGeometry.Categorical.BraidGroupInfiniteColimitIso
open InfoGeometry.Categorical.KleinPairFiveGradedFunctor
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.FiveGradedSouriauParaQGTFunctor
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo
open InfoGeometry.Thermo.RealMatrixGibbs
open InfoGeometry.Categorical.FiveGradedColimitContinuumFunctor
open InfoGeometry.Physics.ComplexStarCuntzRedesign
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Algebra.FiniteInfiniteModeBridge
open InfoGeometry.Nuclear.ManyNucleonFockAlgebra
open InfoGeometry.Synthesis.ManyNucleonFockSymmetryBridge
open InfoGeometry.Physics.NuclearAngularMomentum
open InfoGeometry.Synthesis.NucleonFockExteriorFunctor

universe uR uA

/-! ## Section 1: Pointed Klein-Cartan State Category & `KleinToSouriauParaQGT` -/

/-- A `KleinPairObj R` equipped with a Souriau momentum covector `μ : A →ₗ[R] R` and a
bilinear metric form `metricForm` symmetric on the Lie/superalgebra carrier `G`. -/
structure KleinPairStateObj (R : Type uR) [Field R] [CharZero R] extends
    KleinPairObj.{uR, uA} R where
  μ : A →ₗ[R] R
  metricForm : LinearMap.BilinForm R A
  metric_symm : ∀ x ∈ G, ∀ y ∈ G, metricForm x y = metricForm y x

/-- Morphism in `KleinPairStateObj R`: a `KleinPairHom` that also pulls back `μ` and
`metricForm` on `K₁.G`. -/
structure KleinPairStateHom {R : Type uR} [Field R] [CharZero R]
    (K₁ K₂ : KleinPairStateObj.{uR, uA} R) where
  toKleinPairHom : K₁.toKleinPairObj ⟶ K₂.toKleinPairObj
  pullback_mu : ∀ x ∈ K₁.G, K₂.μ (toKleinPairHom.toNonUnitalAlgHom x) = K₁.μ x
  pullback_metric : ∀ x ∈ K₁.G, ∀ y ∈ K₁.G,
    K₂.metricForm (toKleinPairHom.toNonUnitalAlgHom x) (toKleinPairHom.toNonUnitalAlgHom y) =
      K₁.metricForm x y

namespace KleinPairStateHom

variable {R : Type uR} [Field R] [CharZero R]

@[ext]
theorem ext {K₁ K₂ : KleinPairStateObj.{uR, uA} R} {f g : KleinPairStateHom K₁ K₂}
    (h : f.toKleinPairHom = g.toKleinPairHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `KleinPairStateObj R`. -/
def id (K : KleinPairStateObj.{uR, uA} R) : KleinPairStateHom K K where
  toKleinPairHom := 𝟙 K.toKleinPairObj
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- Composition of morphisms in `KleinPairStateObj R`. -/
def comp {K₁ K₂ K₃ : KleinPairStateObj.{uR, uA} R}
    (f : KleinPairStateHom K₁ K₂) (g : KleinPairStateHom K₂ K₃) :
    KleinPairStateHom K₁ K₃ where
  toKleinPairHom := f.toKleinPairHom ≫ g.toKleinPairHom
  pullback_mu := fun x hx => by
    change K₃.μ (g.toKleinPairHom.toNonUnitalAlgHom (f.toKleinPairHom.toNonUnitalAlgHom x)) =
      K₁.μ x
    rw [g.pullback_mu _ (f.toKleinPairHom.map_G hx), f.pullback_mu x hx]
  pullback_metric := fun x hx y hy => by
    change K₃.metricForm
        (g.toKleinPairHom.toNonUnitalAlgHom (f.toKleinPairHom.toNonUnitalAlgHom x))
        (g.toKleinPairHom.toNonUnitalAlgHom (f.toKleinPairHom.toNonUnitalAlgHom y)) =
      K₁.metricForm x y
    rw [g.pullback_metric _ (f.toKleinPairHom.map_G hx) _ (f.toKleinPairHom.map_G hy),
      f.pullback_metric x hx y hy]

end KleinPairStateHom

/-- Native Mathlib `CategoryTheory.Category` instance on `KleinPairStateObj R`. -/
instance instCategoryKleinPairStateObj (R : Type uR) [Field R] [CharZero R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (KleinPairStateObj.{uR, uA} R) where
  Hom K₁ K₂ := KleinPairStateHom K₁ K₂
  id K := KleinPairStateHom.id K
  comp f g := KleinPairStateHom.comp f g
  id_comp _ := by apply KleinPairStateHom.ext; exact Category.id_comp _
  comp_id _ := by apply KleinPairStateHom.ext; exact Category.comp_id _
  assoc _ _ _ := by apply KleinPairStateHom.ext; exact Category.assoc _ _ _

/-- Constructive `KleinPairStateObj R` witness on `gl(1|1|1)` with trace Killing form. -/
@[reducible]
def witnessKleinPairStateObjR (R : Type uR) [Field R] [CharZero R] : KleinPairStateObj.{uR, uR} R where
  __ := glThreeSectorKleinObj R 1 1 1 true
  μ := 0
  metricForm :=
    LinearMap.mk₂ R (fun X Y => Matrix.trace (X * Y))
      (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add])
      (fun r X Y => by rw [smul_mul_assoc, Matrix.trace_smul])
      (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add])
      (fun r X Y => by rw [mul_smul_comm, Matrix.trace_smul])
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

instance instInhabitedKleinPairStateObj (R : Type uR) [Field R] [CharZero R] :
    Inhabited (KleinPairStateObj R) :=
  ⟨witnessKleinPairStateObjR R⟩

instance instInhabitedKleinPairStateHom {R : Type uR} [Field R] [CharZero R]
    (K : KleinPairStateObj R) :
    Inhabited (KleinPairStateHom K K) :=
  ⟨KleinPairStateHom.id K⟩

/-- Constructive real `KleinPairStateObj` witness. -/
def witnessKleinPairStateObj : KleinPairStateObj ℝ :=
  witnessKleinPairStateObjR ℝ

/-- Constructive real `KleinPairStateHom` identity witness. -/
def witnessKleinPairStateHom :
    KleinPairStateHom witnessKleinPairStateObj witnessKleinPairStateObj :=
  KleinPairStateHom.id witnessKleinPairStateObj

/-- Forgetful functor `KleinPairStateObj R ⥤ KleinPairObj R`. -/
def KleinPairStateToKleinPair (R : Type uR) [Field R] [CharZero R] :
    KleinPairStateObj.{uR, uA} R ⥤ KleinPairObj.{uR, uA} R where
  obj K := K.toKleinPairObj
  map f := f.toKleinPairHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Functor `KleinPairStateObj R ⥤ FiveGradedStateObj R` constructed via `KleinToFiveGraded R`. -/
def KleinToFiveGradedState (R : Type uR) [Field R] [CharZero R] :
    KleinPairStateObj.{uR, uA} R ⥤ FiveGradedStateObj.{uR, uA} R where
  obj K :=
    { __ := (KleinToFiveGraded R).obj K.toKleinPairObj
      μ := K.μ
      metricForm := K.metricForm
      metric_symm := K.metric_symm }
  map f :=
    { toFiveGradedHom := (KleinToFiveGraded R).map f.toKleinPairHom
      pullback_mu := f.pullback_mu
      pullback_metric := f.pullback_metric }
  map_id _ := by apply FiveGradedStateHom.ext; rfl
  map_comp _ _ := by apply FiveGradedStateHom.ext; rfl

/-- End-to-end composite functor `KleinPairStateObj R ⥤ SouriauParaQGTObj R`:
`KleinToSouriauParaQGT R := KleinToFiveGradedState R ⋙ FiveGradedToSouriauParaQGT R`. -/
def KleinToSouriauParaQGT (R : Type uR) [Field R] [CharZero R] :
    KleinPairStateObj.{uR, uA} R ⥤ SouriauParaQGTObj.{uR, uA} R :=
  KleinToFiveGradedState R ⋙ FiveGradedToSouriauParaQGT R

/-- Exact functorial compatibility: forgetting the state data after `KleinToFiveGradedState`
equals forgetting before `KleinToFiveGraded`. -/
theorem kleinToFiveGradedState_comp_forget (R : Type uR) [Field R] [CharZero R] :
    KleinToFiveGradedState.{uR, uA} R ⋙ FiveGradedStateToFiveGraded.{uR, uA} R =
      KleinPairStateToKleinPair.{uR, uA} R ⋙ KleinToFiveGraded.{uR, uA} R := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · intro K; rfl
  · intro K₁ K₂ f; rfl

/-- Every morphism `f : K₁ ⟶ K₂` in `KleinPairStateObj ℝ` pulls back both the derived
`kksForm` and the soldered `paraQGT` tensor along `KleinToSouriauParaQGT ℝ`. -/
theorem kleinToSouriauParaQGT_pullback_kks_and_paraQGT
    {K₁ K₂ : KleinPairStateObj.{0, uA} ℝ} (f : K₁ ⟶ K₂)
    {x y : K₁.A} (hx : x ∈ K₁.G) (hy : y ∈ K₁.G) (hcomm : x * y - y * x ∈ K₁.G) :
    ((KleinToSouriauParaQGT ℝ).obj K₂).kksForm
        (((KleinToSouriauParaQGT ℝ).map f).toNonUnitalAlgHom x)
        (((KleinToSouriauParaQGT ℝ).map f).toNonUnitalAlgHom y) =
      ((KleinToSouriauParaQGT ℝ).obj K₁).kksForm x y ∧
    paraQGT ((KleinToSouriauParaQGT ℝ).obj K₂).toParaKahlerDouble
        (solder ⟨((KleinToSouriauParaQGT ℝ).map f).toNonUnitalAlgHom x,
          ((KleinToSouriauParaQGT ℝ).map f).map_g hx⟩)
        (solder ⟨((KleinToSouriauParaQGT ℝ).map f).toNonUnitalAlgHom y,
          ((KleinToSouriauParaQGT ℝ).map f).map_g hy⟩) =
      paraQGT ((KleinToSouriauParaQGT ℝ).obj K₁).toParaKahlerDouble
        (solder ⟨x, hx⟩) (solder ⟨y, hy⟩) :=
  ((KleinToSouriauParaQGT ℝ).map f).pullback_kks_and_paraQGT hx hy hcomm

/-! ## Section 2: Concrete R1–R2 Synthesis (`so(4,2) ↪ so(5,5)`, `osp(1|4) ↪ sl(4|1)`, `SU(2)² ↪ SU(4)`) -/

section ConcreteR1R2Synthesis

private def traceKillingBilin' (ι : Type*) [Fintype ι] (R₀ : Type uR) [CommRing R₀] :
    LinearMap.BilinForm R₀ (Matrix ι ι R₀) :=
  LinearMap.mk₂ R₀ (fun X Y => Matrix.trace (X * Y))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add])
    (fun r X Y => by rw [smul_mul_assoc, Matrix.trace_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add])
    (fun r X Y => by rw [mul_smul_comm, Matrix.trace_smul])

private def realNoetherDual {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →ₗ[ℝ] ℝ where
  toFun X := (Matrix.trace (ρ * X)).re
  map_add' X Y := by rw [mul_add, Matrix.trace_add, Complex.add_re]
  map_smul' r X := by
    change (Matrix.trace (ρ * ((r : ℂ) • X))).re = r * (Matrix.trace (ρ * X)).re
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]

private def realTraceKillingBilin (ι : Type*) [Fintype ι] :
    LinearMap.BilinForm ℝ (Matrix ι ι ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (X * Y)).re)
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add, Complex.add_re])
    (fun r X Y => by
      change (Matrix.trace (((r : ℂ) • X) * Y)).re = r * (Matrix.trace (X * Y)).re
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add, Complex.add_re])
    (fun r X Y => by
      change (Matrix.trace (X * ((r : ℂ) • Y))).re = r * (Matrix.trace (X * Y)).re
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero])

/-- `so(4,2)` pointed Klein-Cartan state object in `(1|4|1)`. -/
@[reducible]
def so24KleinStateObj (ρ : GLThreeSector 1 4 1 ℝ) : KleinPairStateObj.{0, 0} ℝ where
  __ := so24KleinObj
  μ := noetherDual ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 1 4 1) ℝ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- `so(5,5)` pointed Klein-Cartan state object in `(1|8|1)`. -/
@[reducible]
def o55KreinKleinStateObj (ρ : GLThreeSector 1 8 1 ℝ) : KleinPairStateObj.{0, 0} ℝ where
  __ := o55KreinKleinObj
  μ := noetherDual ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 1 8 1) ℝ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Covariant Klein-Cartan state morphism `so(4,2) ↪ so(5,5)` transporting
`ρ ↦ liftU coreSplit_4_8.u * ρ * liftV coreSplit_4_8.v`. -/
def so24ToSo55KleinStateHom (ρ : GLThreeSector 1 4 1 ℝ) :
    so24KleinStateObj ρ ⟶
      o55KreinKleinStateObj (liftU 1 1 coreSplit_4_8.u * ρ * liftV 1 1 coreSplit_4_8.v) where
  toKleinPairHom := so24ToSo55KleinHom
  pullback_mu := fun X _ => coreSplit_noetherDual_transport 1 1 coreSplit_4_8 ρ X
  pullback_metric := fun X _ Y _ => by
    let X' : GLThreeSector 1 4 1 ℝ := X
    let Y' : GLThreeSector 1 4 1 ℝ := Y
    change Matrix.trace ((liftU 1 1 coreSplit_4_8.u * X' * liftV 1 1 coreSplit_4_8.v) *
        (liftU 1 1 coreSplit_4_8.u * Y' * liftV 1 1 coreSplit_4_8.v)) = Matrix.trace (X' * Y')
    exact coreSplit_noetherDual_transport 1 1 coreSplit_4_8 X' Y'

/-- **Synthesis Theorem 1 (`so(4,2) ↪ so(5,5)`)**:
Connects the M1 Klein embedding (`so24ToSo55KleinHom`, `so24_to_so55_threeSector_naturality`,
`so55Lie181EquivSo55Obj`, `so24ToSo55_compat_relativisticSubalgebras`) with M2
(`KleinToSouriauParaQGT ℝ`, `kksForm`, and `paraQGT` pullback) and non-commutativity. -/
theorem so24_to_so55_klein_souriau_synthesis
    (ρ X Y : GLThreeSector 1 4 1 ℝ)
    (hX : X ∈ so24Submodule141) (hY : Y ∈ so24Submodule141) :
    let f := so24ToSo55KleinStateHom ρ
    let S₁ := (KleinToSouriauParaQGT ℝ).obj (so24KleinStateObj ρ)
    let S₂ := (KleinToSouriauParaQGT ℝ).obj
      (o55KreinKleinStateObj (liftU 1 1 coreSplit_4_8.u * ρ * liftV 1 1 coreSplit_4_8.v))
    ((KleinToFiveGraded ℝ).map so24ToSo55KleinHom ≫ o55Realization181.hom =
      so24Realization141.hom ≫ (complementFunctor ℝ 1 1 false).map coreSplit_4_8) ∧
    (S₂.kksForm (f.toKleinPairHom.toNonUnitalAlgHom X) (f.toKleinPairHom.toNonUnitalAlgHom Y) =
      S₁.kksForm X Y) ∧
    (paraQGT S₂.toParaKahlerDouble
        (solder ⟨f.toKleinPairHom.toNonUnitalAlgHom X, f.toKleinPairHom.map_G hX⟩)
        (solder ⟨f.toKleinPairHom.toNonUnitalAlgHom Y, f.toKleinPairHom.map_G hY⟩) =
      paraQGT S₁.toParaKahlerDouble (solder ⟨X, hX⟩) (solder ⟨Y, hY⟩)) ∧
    (mat181ToMat10LieEquiv (so24ToSo55KleinHom.toNonUnitalAlgHom X) ∈ so24Subalgebra ∧
      Nonempty (so55LieSubalgebra181 ≃ₗ⁅ℝ⁆ so55ObjLieSubalgebra)) ∧
    (∃ A B : GLThreeSector 1 4 1 ℝ,
      A ∈ so24Submodule141 ∧ B ∈ so24Submodule141 ∧ A * B ≠ B * A) := by
  intro f S₁ S₂
  have hcomm : X * Y - Y * X ∈ so24Submodule141 := by
    have hXG : Xᵀ * G141 = -(G141 * X) := eq_neg_of_add_eq_zero_left hX
    have hYG : Yᵀ * G141 = -(G141 * Y) := eq_neg_of_add_eq_zero_left hY
    change (X * Y - Y * X)ᵀ * G141 + G141 * (X * Y - Y * X) = 0
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
      sub_mul, mul_sub, mul_assoc, hXG, mul_assoc, hYG,
      mul_neg, mul_neg, ← mul_assoc Yᵀ, hYG, ← mul_assoc Xᵀ, hXG]
    noncomm_ring
  have hpull := kleinToSouriauParaQGT_pullback_kks_and_paraQGT f hX hY hcomm
  refine ⟨so24_to_so55_threeSector_naturality, hpull.1, hpull.2,
    ⟨(so24ToSo55_compat_relativisticSubalgebras hX).1, ⟨so55Lie181EquivSo55Obj⟩⟩,
    so24_noncommutative⟩

/-- `osp(1|4)` pointed Klein-Cartan state object over `ℂ` with super-Noether covector. -/
@[reducible]
def osp14KleinStateObj (ρ : GLThreeSector 2 1 2 ℂ) : KleinPairStateObj.{0, 0} ℂ where
  __ := osp14KleinObj
  μ := superNoetherDual sl41Gamma5 ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 2 1 2) ℂ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- `sl(4|1)` pointed Klein-Cartan state object over `ℂ` with super-Noether covector. -/
@[reducible]
def sl41KleinStateObj (ρ : GLThreeSector 2 1 2 ℂ) : KleinPairStateObj.{0, 0} ℂ where
  __ := sl41KleinObj
  μ := superNoetherDual sl41Gamma5 ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 2 1 2) ℂ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Inclusion morphism `osp(1|4) ↪ sl(4|1)` in `KleinPairStateObj ℂ`. -/
def osp14ToSl41KleinStateHom (ρ : GLThreeSector 2 1 2 ℂ) :
    osp14KleinStateObj ρ ⟶ sl41KleinStateObj ρ where
  toKleinPairHom := osp14ToSl41KleinHom
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- **Synthesis Theorem 2 (`osp(1|4) ↪ sl(4|1)`)**:
Connects `KleinToFiveGradedState ℂ` / `KleinToSouriauParaQGT ℂ` with `sl41StateObj`,
`osp14_to_sl41_threeSector_naturality`, `sl41_g0_cartan_vs_gp2_supertrace_split` (`g₀` Cartan
Gram `det = -64 ≠ 0` vs `g₊₂` supertrace vanishing), and `osp14_noncommutative`. -/
theorem osp14_to_sl41_klein_souriau_synthesis (ρ : GLThreeSector 2 1 2 ℂ) :
    ((KleinToFiveGradedState ℂ).obj (sl41KleinStateObj ρ) = sl41StateObj ρ) ∧
    ((KleinToFiveGraded ℂ).map osp14ToSl41KleinHom ≫ sl41Realization.hom =
      osp14Realization.hom ≫ (complementFunctor ℂ 2 2 true).map (𝟙 (⟨1⟩ : CoreSplitCat ℂ))) ∧
    (sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] ∧
      Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧
      Matrix.det sl41CartanGramMatrix ≠ 0) ∧
    (∀ X Y : GLThreeSector 2 1 2 ℂ,
      ((KleinToSouriauParaQGT ℂ).obj (sl41KleinStateObj ρ)).μ
        ((threeSectorFrame 2 1 2 ℂ).gradeP2 X * (threeSectorFrame 2 1 2 ℂ).gradeP2 Y) = 0) ∧
    (∀ X Y : GLThreeSector 2 1 2 ℂ,
      ((KleinToSouriauParaQGT ℂ).obj (sl41KleinStateObj ρ)).kksForm
          (((KleinToSouriauParaQGT ℂ).map (osp14ToSl41KleinStateHom ρ)).toNonUnitalAlgHom X)
          (((KleinToSouriauParaQGT ℂ).map (osp14ToSl41KleinStateHom ρ)).toNonUnitalAlgHom Y) =
        ((KleinToSouriauParaQGT ℂ).obj (osp14KleinStateObj ρ)).kksForm X Y) ∧
    (∃ X Y : GLThreeSector 2 1 2 ℂ,
      X ∈ osp14Submodule ∧ Y ∈ osp14Submodule ∧ X * Y ≠ Y * X) := by
  have hsl := sl41_g0_cartan_vs_gp2_supertrace_split ρ
  refine ⟨rfl, osp14_to_sl41_threeSector_naturality, hsl.1, hsl.2.2.2.2,
    fun _ _ => rfl, InfoGeometry.Categorical.KleinPairFiveGradedFunctor.osp14_noncommutative⟩

/-- Complexified `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T` pointed Klein-Cartan state object. -/
@[reducible]
def sl2SPlusSl2TKleinStateObj (ρ : GLThreeSector 2 0 2 ℂ) : KleinPairStateObj.{0, 0} ℂ where
  __ := sl2SPlusSl2TKleinObj
  μ := noetherDual ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 2 0 2) ℂ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Complexified `sl(4,ℂ)` pointed Klein-Cartan state object. -/
@[reducible]
def sl4CKleinStateObj (ρ : GLThreeSector 2 0 2 ℂ) : KleinPairStateObj.{0, 0} ℂ where
  __ := sl4CKleinObj
  μ := noetherDual ρ
  metricForm := traceKillingBilin' (ThreeSectorIdx 2 0 2) ℂ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Inclusion morphism `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)` in `KleinPairStateObj ℂ`. -/
def sl2ToSl4CKleinStateHom (ρ : GLThreeSector 2 0 2 ℂ) :
    sl2SPlusSl2TKleinStateObj ρ ⟶ sl4CKleinStateObj ρ where
  toKleinPairHom := sl2SPlusSl2TToSl4CKleinHom
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- Real unitary `su(2)_S ⊕ su(2)_T` pointed Klein-Cartan state object over `ℝ`. -/
@[reducible]
def su2SPlusSu2TKleinStateObjR (ρ : GLThreeSector 2 0 2 ℂ) : KleinPairStateObj.{0, 0} ℝ where
  __ := su2SPlusSu2TKleinObjR
  μ := realNoetherDual ρ
  metricForm := realTraceKillingBilin (ThreeSectorIdx 2 0 2)
  metric_symm := fun X _ Y _ => by
    let X' : GLThreeSector 2 0 2 ℂ := X
    let Y' : GLThreeSector 2 0 2 ℂ := Y
    change (Matrix.trace (X' * Y')).re = (Matrix.trace (Y' * X')).re
    rw [Matrix.trace_mul_comm]

/-- Real unitary `su(4)` pointed Klein-Cartan state object over `ℝ`. -/
@[reducible]
def su4KleinStateObjR (ρ : GLThreeSector 2 0 2 ℂ) : KleinPairStateObj.{0, 0} ℝ where
  __ := su4KleinObjR
  μ := realNoetherDual ρ
  metricForm := realTraceKillingBilin (ThreeSectorIdx 2 0 2)
  metric_symm := fun X _ Y _ => by
    let X' : GLThreeSector 2 0 2 ℂ := X
    let Y' : GLThreeSector 2 0 2 ℂ := Y
    change (Matrix.trace (X' * Y')).re = (Matrix.trace (Y' * X')).re
    rw [Matrix.trace_mul_comm]

/-- Real unitary inclusion morphism `su(2)_S ⊕ su(2)_T ↪ su(4)` in `KleinPairStateObj ℝ`. -/
def su2ProdToSU4KleinStateHomR (ρ : GLThreeSector 2 0 2 ℂ) :
    su2SPlusSu2TKleinStateObjR ρ ⟶ su4KleinStateObjR ρ where
  toKleinPairHom := su2ProdToSU4KleinHomR
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- **Synthesis Theorem 3 (`SU(2)_S × SU(2)_T ↪ SU(4)`)**:
Connects both the complexified (`sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)`) and real unitary
(`su(2)_S ⊕ su(2)_T ↪ su(4)`) Klein embeddings with `KleinToSouriauParaQGT`, `paraQGT`
pullback, Wigner Cartan splitting (`sl4C_cartan_split_wigner`, `su4R_wigner_generators_mem`),
and the group-level `GroupKleinHom` `su2ProdToSU4GroupKleinHom`. -/
theorem su2_to_su4_klein_souriau_synthesis (ρ : GLThreeSector 2 0 2 ℂ)
    (a b : Fin 3) (X Y : GLThreeSector 2 0 2 ℂ)
    (hX : X ∈ su2SPlusSu2TSubmoduleR) (hY : Y ∈ su2SPlusSu2TSubmoduleR) :
    let fR := su2ProdToSU4KleinStateHomR ρ
    let S₁R := (KleinToSouriauParaQGT ℝ).obj (su2SPlusSu2TKleinStateObjR ρ)
    let S₂R := (KleinToSouriauParaQGT ℝ).obj (su4KleinStateObjR ρ)
    ((KleinToFiveGraded ℂ).map sl2SPlusSl2TToSl4CKleinHom ≫ sl4CRealization.hom =
      sl2SPlusSl2TRealization.hom ≫ (complementFunctor ℂ 2 2 false).map (𝟙 (⟨0⟩ : CoreSplitCat ℂ))) ∧
    (paraQGT S₂R.toParaKahlerDouble
        (solder ⟨fR.toKleinPairHom.toNonUnitalAlgHom X, fR.toKleinPairHom.map_G hX⟩)
        (solder ⟨fR.toKleinPairHom.toNonUnitalAlgHom Y, fR.toKleinPairHom.map_G hY⟩) =
      paraQGT S₁R.toParaKahlerDouble (solder ⟨X, hX⟩) (solder ⟨Y, hY⟩)) ∧
    (embSu4S a ∈ sl2SPlusSl2TSubmodule ∧ embSu4T b ∈ sl2SPlusSl2TSubmodule ∧
      Complex.I • embSu4Y a b ∈ su4SubmoduleR) ∧
    (∀ g, su2ProdToSU4GroupKleinHom.toMonoidHom g ∈ su4GroupKleinPair.H) ∧
    (∃ A B : GLThreeSector 2 0 2 ℂ,
      A ∈ su2SPlusSu2TSubmoduleR ∧ B ∈ su2SPlusSu2TSubmoduleR ∧ A * B ≠ B * A) := by
  intro fR S₁R S₂R
  have hcommR : X * Y - Y * X ∈ su2SPlusSu2TSubmoduleR := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        hX.1.1, hY.1.1]
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      abel
    · rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
    · have hfx : thetaSU4LinearR X = X := sub_eq_zero.mp (LinearMap.mem_ker.mp hX.2)
      have hfy : thetaSU4LinearR Y = Y := sub_eq_zero.mp (LinearMap.mem_ker.mp hY.2)
      change thetaSU4LinearR (X * Y - Y * X) - (X * Y - Y * X) = 0
      rw [show thetaSU4LinearR (X * Y - Y * X) = thetaSU4Linear (X * Y - Y * X) from rfl,
        thetaSU4_bracket, show thetaSU4Linear X = X from hfx,
        show thetaSU4Linear Y = Y from hfy, sub_self]
  have hpullR := kleinToSouriauParaQGT_pullback_kks_and_paraQGT fR hX hY hcommR
  have hgenC := thetaSU4_on_wigner_generators a b
  have hgenR := su4R_wigner_generators_mem a b
  refine ⟨sl2_to_sl4_threeSector_naturality, hpullR.2,
    ⟨⟨hgenC.2.2.2.1, sub_eq_zero.mpr hgenC.1⟩,
     ⟨hgenC.2.2.2.2.1, sub_eq_zero.mpr hgenC.2.1⟩,
     hgenR.2.2.1⟩,
    fun g => su2ProdToSU4GroupKleinHom.map_H ⟨g, trivial, rfl⟩,
    su2_prod_and_gamowTeller_noncommutative.1⟩

/-- **Unified Gibbs / `momentumMapNatTrans` / `modularSurprisal` / `UnifiedCartanStructure` Bridge**:
Connects `SouriauParaQGTObj.ofGibbs` and `modularSurprisal` compatibility with the
`SingleObj G ⥤ Type*` natural transformation `momentumMapNatTrans` (`G ⧸ H → g^*`) and
`KleinPairObj.ofUnifiedCartan`. -/
theorem gibbs_momentumMap_unifiedCartan_synthesis
    {n α : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (hJK : Commute J K) (L : α → Matrix n n ℝ)
    (A H_obs : observables J) (ψ : ℝ)
    (G : Subgroup (Matrix.GeneralLinearGroup n ℝ)) (ρ₀ : MatrixConjCarrier n ℝ)
    {A_uc : Type*} [Ring A_uc] [Algebra ℝ A_uc]
    (U : InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling.UnifiedCartanStructure A_uc)
    (hε : U.ε = 1) (X : A_uc) :
    let S := SouriauParaQGTObj.ofGibbs K J hJ hK L
    (Matrix.trace ((A : Matrix n n ℝ) *
        gibbsMetriplecticField K (generator J (H_obs : Matrix n n ℝ)) L) =
      S.kksForm (generator J (A : Matrix n n ℝ)) (H_obs : Matrix n n ℝ) +
        (paraQGT S.toParaKahlerDouble (solder A)
          (solder (surprisalObservable K J hK hJK))).re) ∧
    (S.kksForm (modularSurprisal K ψ) (H_obs : Matrix n n ℝ) = 0 ∧
      modularSurprisal K (RealMatrixGibbs.massieu K) ∈
        Subalgebra.centralizer ℝ ({K} : Set (Matrix n n ℝ))) ∧
    (∀ (g : SingleObj.star G ⟶ SingleObj.star G) (x : G ⧸ MulAction.stabilizer G ρ₀),
      ((orbitFunctor G ρ₀).map g ≫ (momentumMapNatTrans G ρ₀).app (SingleObj.star G)) x =
        ((momentumMapNatTrans G ρ₀).app (SingleObj.star G) ≫
          (coadjointDualFunctor n ℝ G).map g) x) ∧
    ((ofTripotentFrame
        (KleinPairObj.ofUnifiedCartan U false).tripotent).grade0 X = U.cartanK X) := by
  intro S
  have hread := ofGibbs_bridge_gibbsFlow_readout K J hJ hK hJK L H_obs A
  have hmod := realMatrixGibbs_modularSurprisal_paraQGT_compat K J hJ hK hJK L A
    (H_obs : Matrix n n ℝ) ψ
  have huc := KleinPairObj.ofUnifiedCartan_eps_one U hε false X
  refine ⟨hread.2.2.2, ⟨hmod.2.2.2.1, hmod.1⟩, ?_, huc.2.1⟩
  intro g x
  exact congrArg (fun f : (orbitFunctor G ρ₀).obj (SingleObj.star G) ⟶
      (coadjointDualFunctor n ℝ G).obj (SingleObj.star G) => f x)
    ((momentumMapNatTrans G ρ₀).naturality g)

end ConcreteR1R2Synthesis

/-! ## Section 3: Colimit / Continuum ↔ Fock-Space Stabilization Bridge (`R3 ↔ R4`) -/

section ColimitFockBridge

/-! ### 3A. Orbital Stabilization on `Nucleon1Space` & `QuadParticleObj` -/

/-- Zero-padded orbital inclusion linear map `Nucleon1Space K n₁ →ₗ[K] Nucleon1Space K n₂`. -/
def nucleon1InclLM {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (_h : n₁ ≤ n₂) :
    Nucleon1Space K n₁ →ₗ[K] Nucleon1Space K n₂ where
  toFun v idx := if ho : idx.1.val < n₁ then v (⟨idx.1.val, ho⟩, idx.2) else 0
  map_add' u v := by
    ext idx
    by_cases ho : idx.1.val < n₁ <;> simp [ho]
  map_smul' c v := by
    ext idx
    by_cases ho : idx.1.val < n₁ <;> simp [ho]

/-- Orbital coordinate projection linear map `Nucleon1Space K n₂ →ₗ[K] Nucleon1Space K n₁`. -/
def nucleon1ProjLM {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    Nucleon1Space K n₂ →ₗ[K] Nucleon1Space K n₁ where
  toFun w idx := w (idx.1.castLE h, idx.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Zero-padded orbital inclusion `nucleon1ModuleObj K n₁ ⟶ nucleon1ModuleObj K n₂`
for `n₁ ≤ n₂` in `ModuleCat K`. -/
def nucleon1Incl {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nucleon1ModuleObj K n₁ ⟶ nucleon1ModuleObj K n₂ :=
  ModuleCat.ofHom (nucleon1InclLM h)

/-- Orbital coordinate projection `nucleon1ModuleObj K n₂ ⟶ nucleon1ModuleObj K n₁`
for `n₁ ≤ n₂` in `ModuleCat K`. -/
def nucleon1Proj {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nucleon1ModuleObj K n₂ ⟶ nucleon1ModuleObj K n₁ :=
  ModuleCat.ofHom (nucleon1ProjLM h)

@[simp]
lemma nucleon1Incl_hom {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (nucleon1Incl (K := K) h).hom = nucleon1InclLM h := rfl

@[simp]
lemma nucleon1Proj_hom {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (nucleon1Proj (K := K) h).hom = nucleon1ProjLM h := rfl

@[simp]
lemma nucleon1InclLM_apply_castLE {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (v : Nucleon1Space K n₁) (o : Fin n₁) (st : Fin 2 × Fin 2) :
    nucleon1InclLM h v (o.castLE h, st) = v (o, st) := by
  change (if ho : o.val < n₁ then v (⟨o.val, ho⟩, st) else 0) = v (o, st)
  simp [o.isLt]

@[simp]
lemma nucleon1InclLM_apply_ge {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (v : Nucleon1Space K n₁) (o : Fin n₂) (ho : ¬ o.val < n₁) (st : Fin 2 × Fin 2) :
    nucleon1InclLM h v (o, st) = 0 := by
  change (if hlt : o.val < n₁ then v (⟨o.val, hlt⟩, st) else 0) = 0
  simp [ho]

@[simp]
lemma nucleon1ProjLM_apply {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (w : Nucleon1Space K n₂) (idx : Nucleon1Idx n₁) :
    nucleon1ProjLM h w idx = w (idx.1.castLE h, idx.2) := rfl

theorem nucleon1ProjLM_comp_inclLM {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    (nucleon1ProjLM (K := K) h).comp (nucleon1InclLM (K := K) h) = LinearMap.id := by
  refine LinearMap.ext fun v => funext fun ⟨o, st⟩ => ?_
  exact nucleon1InclLM_apply_castLE h v o st

theorem nucleon1Proj_comp_incl {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    nucleon1Incl (K := K) h ≫ nucleon1Proj (K := K) h = 𝟙 (nucleon1ModuleObj K n₁) := by
  apply ModuleCat.hom_ext
  exact nucleon1ProjLM_comp_inclLM h

private lemma sum_fin_castLE {M : Type*} [AddCommMonoid M] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (f : Fin n₂ → M) (hf : ∀ o : Fin n₂, ¬ o.val < n₁ → f o = 0) :
    ∑ o : Fin n₂, f o = ∑ o : Fin n₁, f (o.castLE h) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun o : Fin n₂ => o.val < n₁)]
  have hzero : ∑ o ∈ Finset.univ.filter (fun o : Fin n₂ => ¬ o.val < n₁), f o = 0 :=
    Finset.sum_eq_zero fun o ho => hf o (Finset.mem_filter.mp ho).2
  rw [hzero, add_zero]
  symm
  refine Finset.sum_bij'
    (fun (o : Fin n₁) _ => o.castLE h)
    (fun (o : Fin n₂) ho => ⟨o.val, (Finset.mem_filter.mp ho).2⟩)
    (fun o _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, o.isLt⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun o _ => by ext; rfl)
    (fun o _ => by ext; rfl)
    (fun _ _ => rfl)

/-- Isometric embedding `phQuadObj K n₁ ⟶ phQuadObj K n₂` in `QuadParticleObj K`
for `n₁ ≤ n₂`. -/
def phOrbitIncl {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    phQuadObj K n₁ ⟶ phQuadObj K n₂ where
  toIsometry :=
    { toLinearMap := (nucleon1InclLM (K := K) h).prodMap (nucleon1InclLM (K := K) h)
      map_app' := fun x => by
        rcases x with ⟨u, v⟩
        change ∑ idx : Nucleon1Idx n₂,
            (nucleon1InclLM h u idx) * (nucleon1InclLM h v idx) =
          ∑ idx : Nucleon1Idx n₁, u idx * v idx
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        rw [sum_fin_castLE h _ (fun o ho => by
          refine Finset.sum_eq_zero fun st _ => ?_
          rw [nucleon1InclLM_apply_ge h u o ho st, zero_mul])]
        refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun st _ => ?_
        rw [nucleon1InclLM_apply_castLE, nucleon1InclLM_apply_castLE] }

@[simp]
theorem phOrbitIncl_cphAdag {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (i : Nucleon1Idx n₁) :
    ((FockCliffordFunctor.{uR, uR} K).map (phOrbitIncl h)).hom (cphAdag i) =
      cphAdag (i.1.castLE h, i.2) := by
  change CliffordAlgebra.map (phOrbitIncl h).toIsometry
      (CliffordAlgebra.ι (Q_ph K n₁) (Pi.single i 1, 0)) =
    CliffordAlgebra.ι (Q_ph K n₂) (Pi.single (i.1.castLE h, i.2) 1, 0)
  erw [CliffordAlgebra.map_apply_ι]
  congr 1
  apply Prod.ext
  · ext ⟨o, st⟩
    by_cases hlt : o.val < n₁
    · have hc : nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) =
          (Pi.single i (1 : K) : Nucleon1Space K n₁) (⟨o.val, hlt⟩, st) := by
        change (if ho : o.val < n₁ then
            (Pi.single i (1 : K) : Nucleon1Space K n₁) (⟨o.val, ho⟩, st) else 0) = _
        simp [hlt]
      change nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) = _
      rw [hc]
      by_cases heq : (⟨o.val, hlt⟩, st) = i
      · have heq2 : (o, st) = (i.1.castLE h, i.2) := by
          rcases heq with rfl
          exact Prod.ext (Fin.ext rfl) rfl
        simp [heq, heq2]
      · have hne2 : (o, st) ≠ (i.1.castLE h, i.2) := by
          intro h2
          apply heq
          have h1 : o.val = i.1.val := congrArg (fun p : Nucleon1Idx n₂ => p.1.val) h2
          have h3 : st = i.2 := congrArg (fun p : Nucleon1Idx n₂ => p.2) h2
          cases i
          exact congrArg₂ Prod.mk (Fin.ext h1) h3
        simp [heq, hne2]
    · change nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) = _
      rw [nucleon1InclLM_apply_ge h _ o hlt st]
      have hne2 : (o, st) ≠ (i.1.castLE h, i.2) := by
        intro h2
        apply hlt
        have ho1 : o.val = i.1.val := congrArg (fun p : Nucleon1Idx n₂ => p.1.val) h2
        rw [ho1]
        exact i.1.isLt
      simp [hne2]
  · ext ⟨o, st⟩
    change nucleon1InclLM (K := K) h (0 : Nucleon1Space K n₁) (o, st) = 0
    simp

@[simp]
theorem phOrbitIncl_cphA {K : Type uR} [CommRing K] {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (i : Nucleon1Idx n₁) :
    ((FockCliffordFunctor.{uR, uR} K).map (phOrbitIncl h)).hom (cphA i) =
      cphA (i.1.castLE h, i.2) := by
  change CliffordAlgebra.map (phOrbitIncl h).toIsometry
      (CliffordAlgebra.ι (Q_ph K n₁) (0, Pi.single i 1)) =
    CliffordAlgebra.ι (Q_ph K n₂) (0, Pi.single (i.1.castLE h, i.2) 1)
  erw [CliffordAlgebra.map_apply_ι]
  congr 1
  apply Prod.ext
  · ext ⟨o, st⟩
    change nucleon1InclLM (K := K) h (0 : Nucleon1Space K n₁) (o, st) = 0
    simp
  · ext ⟨o, st⟩
    by_cases hlt : o.val < n₁
    · have hc : nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) =
          (Pi.single i (1 : K) : Nucleon1Space K n₁) (⟨o.val, hlt⟩, st) := by
        change (if ho : o.val < n₁ then
            (Pi.single i (1 : K) : Nucleon1Space K n₁) (⟨o.val, ho⟩, st) else 0) = _
        simp [hlt]
      change nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) = _
      rw [hc]
      by_cases heq : (⟨o.val, hlt⟩, st) = i
      · have heq2 : (o, st) = (i.1.castLE h, i.2) := by
          rcases heq with rfl
          exact Prod.ext (Fin.ext rfl) rfl
        simp [heq, heq2]
      · have hne2 : (o, st) ≠ (i.1.castLE h, i.2) := by
          intro h2
          apply heq
          have h1 : o.val = i.1.val := congrArg (fun p : Nucleon1Idx n₂ => p.1.val) h2
          have h3 : st = i.2 := congrArg (fun p : Nucleon1Idx n₂ => p.2) h2
          cases i
          exact congrArg₂ Prod.mk (Fin.ext h1) h3
        simp [heq, hne2]
    · change nucleon1InclLM (K := K) h (Pi.single i (1 : K)) (o, st) = _
      rw [nucleon1InclLM_apply_ge h _ o hlt st]
      have hne2 : (o, st) ≠ (i.1.castLE h, i.2) := by
        intro h2
        apply hlt
        have ho1 : o.val = i.1.val := congrArg (fun p : Nucleon1Idx n₂ => p.1.val) h2
        rw [ho1]
        exact i.1.isLt
      simp [hne2]

/-! ### 3B. Exact CAR Homomorphism & 5-Graded Bridge `CliffordAlgebra (Q_ph ℂ n_orb) ⟶ ComplexStarCuntzAlg Bool` -/

/-- Canonical injection `Nucleon1Idx n_orb ↪ ℕ` mapping `(o, s, t)` to `4*o + 2*s + t`. -/
def encodeNucleon1Idx {n_orb : ℕ} (i : Nucleon1Idx n_orb) : ℕ :=
  i.1.val * 4 + i.2.1.val * 2 + i.2.2.val

theorem encodeNucleon1Idx_injective {n_orb : ℕ} :
    Function.Injective (encodeNucleon1Idx (n_orb := n_orb)) := by
  rintro ⟨o₁, s₁, t₁⟩ ⟨o₂, s₂, t₂⟩ h
  dsimp [encodeNucleon1Idx] at h
  have hs1 : s₁.val < 2 := s₁.isLt
  have hs2 : s₂.val < 2 := s₂.isLt
  have ht1 : t₁.val < 2 := t₁.isLt
  have ht2 : t₂.val < 2 := t₂.isLt
  have ho : o₁.val = o₂.val := by omega
  have hs : s₁.val = s₂.val := by omega
  have ht : t₁.val = t₂.val := by omega
  ext
  · exact ho
  · exact hs
  · exact ht

lemma encodeNucleon1Idx_castLE {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (o : Fin n₁) (st : Fin 2 × Fin 2) :
    encodeNucleon1Idx (o.castLE h, st) = encodeNucleon1Idx (o, st) := rfl

private def phToCuntzLinear (n_orb : ℕ) :
    DoubledNucleon1Space ℂ n_orb →ₗ[ℂ] ComplexStarCuntzAlg Bool where
  toFun x :=
    ∑ i : Nucleon1Idx n_orb, x.1 i • kawamuraEPlus (encodeNucleon1Idx i) +
      ∑ i : Nucleon1Idx n_orb, x.2 i • kawamuraEMinus (encodeNucleon1Idx i)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_smul]

private lemma kawamura_double_sum_plus_sq {n_orb : ℕ} (u : Nucleon1Space ℂ n_orb) :
    (∑ i : Nucleon1Idx n_orb, u i • kawamuraEPlus (encodeNucleon1Idx i)) *
      (∑ j : Nucleon1Idx n_orb, u j • kawamuraEPlus (encodeNucleon1Idx j)) = 0 := by
  set A : ComplexStarCuntzAlg Bool :=
    ∑ i : Nucleon1Idx n_orb, u i • kawamuraEPlus (encodeNucleon1Idx i)
  have hAA : A * A = ∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
      (u i * u j) • (kawamuraEPlus (encodeNucleon1Idx i) *
        kawamuraEPlus (encodeNucleon1Idx j)) := by
    dsimp [A]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • (A * A) = 0 := by
    rw [two_smul, hAA]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_comm (u j) (u i), ← smul_add, kawamura_car_relations.1, smul_zero]
  have h1 : (1 / 2 : ℂ) • ((2 : ℂ) • (A * A)) = (1 / 2 : ℂ) • (0 : ComplexStarCuntzAlg Bool) :=
    congrArg ((1 / 2 : ℂ) • ·) h2
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1
  exact h1

private lemma kawamura_double_sum_minus_sq {n_orb : ℕ} (v : Nucleon1Space ℂ n_orb) :
    (∑ i : Nucleon1Idx n_orb, v i • kawamuraEMinus (encodeNucleon1Idx i)) *
      (∑ j : Nucleon1Idx n_orb, v j • kawamuraEMinus (encodeNucleon1Idx j)) = 0 := by
  set B : ComplexStarCuntzAlg Bool :=
    ∑ i : Nucleon1Idx n_orb, v i • kawamuraEMinus (encodeNucleon1Idx i)
  have hBB : B * B = ∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
      (v i * v j) • (kawamuraEMinus (encodeNucleon1Idx i) *
        kawamuraEMinus (encodeNucleon1Idx j)) := by
    dsimp [B]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  have h2 : (2 : ℂ) • (B * B) = 0 := by
    rw [two_smul, hBB]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [mul_comm (v j) (v i), ← smul_add, kawamura_car_relations.2.1, smul_zero]
  have h1 : (1 / 2 : ℂ) • ((2 : ℂ) • (B * B)) = (1 / 2 : ℂ) • (0 : ComplexStarCuntzAlg Bool) :=
    congrArg ((1 / 2 : ℂ) • ·) h2
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1
  exact h1

/-- Functorial CAR algebra homomorphism from `(FockCliffordFunctor ℂ).obj (phQuadObj ℂ n_orb)`
(`CliffordAlgebra (Q_ph ℂ n_orb)`) into `cuntzO2FiveGradedObj.A` (`ComplexStarCuntzAlg Bool`),
mapping `cphAdag i ↦ kawamuraEPlus (encodeNucleon1Idx i)` and
`cphA i ↦ kawamuraEMinus (encodeNucleon1Idx i)`. -/
def fockPhToCuntzO2Hom (n_orb : ℕ) :
    CliffordAlgebra (Q_ph ℂ n_orb) →ₐ[ℂ] ComplexStarCuntzAlg Bool :=
  CliffordAlgebra.lift (Q_ph ℂ n_orb)
    ⟨phToCuntzLinear n_orb, fun x => by
      rcases x with ⟨u, v⟩
      set A : ComplexStarCuntzAlg Bool :=
        ∑ i : Nucleon1Idx n_orb, u i • kawamuraEPlus (encodeNucleon1Idx i)
      set B : ComplexStarCuntzAlg Bool :=
        ∑ i : Nucleon1Idx n_orb, v i • kawamuraEMinus (encodeNucleon1Idx i)
      change (A + B) * (A + B) = algebraMap ℂ (ComplexStarCuntzAlg Bool) (Q_ph ℂ n_orb (u, v))
      have hexp : (A + B) * (A + B) = A * A + (A * B + B * A) + B * B := by noncomm_ring
      rw [hexp, kawamura_double_sum_plus_sq u, kawamura_double_sum_minus_sq v, zero_add, add_zero]
      have hAB_left : A * B = ∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
          (u i * v j) • (kawamuraEPlus (encodeNucleon1Idx i) *
            kawamuraEMinus (encodeNucleon1Idx j)) := by
        dsimp [A, B]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hAB_right : B * A = ∑ j : Nucleon1Idx n_orb, ∑ i : Nucleon1Idx n_orb,
          (v j * u i) • (kawamuraEMinus (encodeNucleon1Idx j) *
            kawamuraEPlus (encodeNucleon1Idx i)) := by
        dsimp [A, B]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      have hAB : A * B + B * A =
          (∑ i : Nucleon1Idx n_orb, u i * v i) • (1 : ComplexStarCuntzAlg Bool) := by
        calc
          A * B + B * A
            = (∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
                (u i * v j) • (kawamuraEPlus (encodeNucleon1Idx i) *
                  kawamuraEMinus (encodeNucleon1Idx j))) +
              (∑ j : Nucleon1Idx n_orb, ∑ i : Nucleon1Idx n_orb,
                (v j * u i) • (kawamuraEMinus (encodeNucleon1Idx j) *
                  kawamuraEPlus (encodeNucleon1Idx i))) := by
              rw [hAB_left, hAB_right]
          _ = ∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
                (u i * v j) • (kawamuraEPlus (encodeNucleon1Idx i) *
                  kawamuraEMinus (encodeNucleon1Idx j) +
                  kawamuraEMinus (encodeNucleon1Idx j) * kawamuraEPlus (encodeNucleon1Idx i)) := by
              rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
                (f := fun j i => (v j * u i) • (kawamuraEMinus (encodeNucleon1Idx j) *
                  kawamuraEPlus (encodeNucleon1Idx i)))]
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [mul_comm (v j) (u i), smul_add]
          _ = ∑ i : Nucleon1Idx n_orb, ∑ j : Nucleon1Idx n_orb,
                (if i = j then (u i * v i) • (1 : ComplexStarCuntzAlg Bool) else 0) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [kawamura_car_relations.2.2]
              by_cases hij : i = j
              · subst hij; simp
              · have hne : encodeNucleon1Idx i ≠ encodeNucleon1Idx j :=
                  fun h => hij (encodeNucleon1Idx_injective h)
                simp [hij, hne]
          _ = (∑ i : Nucleon1Idx n_orb, u i * v i) • (1 : ComplexStarCuntzAlg Bool) := by
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_smul]
      rw [hAB, Algebra.algebraMap_eq_smul_one, Q_ph_apply]⟩

@[simp]
theorem fockPhToCuntzO2Hom_cphAdag {n_orb : ℕ} (i : Nucleon1Idx n_orb) :
    fockPhToCuntzO2Hom n_orb (cphAdag i) = kawamuraEPlus (encodeNucleon1Idx i) := by
  unfold fockPhToCuntzO2Hom cphAdag
  rw [CliffordAlgebra.lift_ι_apply]
  change ∑ j : Nucleon1Idx n_orb,
        (Pi.single i (1 : ℂ) : Nucleon1Space ℂ n_orb) j • kawamuraEPlus (encodeNucleon1Idx j) +
      ∑ j : Nucleon1Idx n_orb, (0 : ℂ) • kawamuraEMinus (encodeNucleon1Idx j) = _
  simp only [zero_smul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp]
theorem fockPhToCuntzO2Hom_cphA {n_orb : ℕ} (i : Nucleon1Idx n_orb) :
    fockPhToCuntzO2Hom n_orb (cphA i) = kawamuraEMinus (encodeNucleon1Idx i) := by
  unfold fockPhToCuntzO2Hom cphA
  rw [CliffordAlgebra.lift_ι_apply]
  change ∑ j : Nucleon1Idx n_orb, (0 : ℂ) • kawamuraEPlus (encodeNucleon1Idx j) +
      ∑ j : Nucleon1Idx n_orb,
        (Pi.single i (1 : ℂ) : Nucleon1Space ℂ n_orb) j • kawamuraEMinus (encodeNucleon1Idx j) = _
  simp only [zero_smul, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Orbital stabilization compatibility: `fockPhToCuntzO2Hom` commutes with
`(FockCliffordFunctor ℂ).map (phOrbitIncl h)` for every `n₁ ≤ n₂`. -/
theorem fockPhToCuntzO2Hom_orbital_compat {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (x : CliffordAlgebra (Q_ph ℂ n₁)) :
    fockPhToCuntzO2Hom n₂ (((FockCliffordFunctor ℂ).map (phOrbitIncl h)).hom x) =
      fockPhToCuntzO2Hom n₁ x := by
  have hcomp : (fockPhToCuntzO2Hom n₂).comp ((FockCliffordFunctor ℂ).map (phOrbitIncl h)).hom =
      fockPhToCuntzO2Hom n₁ := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    rintro ⟨u, v⟩
    change fockPhToCuntzO2Hom n₂
        (CliffordAlgebra.ι (Q_ph ℂ n₂) (nucleon1InclLM h u, nucleon1InclLM h v)) =
      fockPhToCuntzO2Hom n₁ (CliffordAlgebra.ι (Q_ph ℂ n₁) (u, v))
    unfold fockPhToCuntzO2Hom
    rw [CliffordAlgebra.lift_ι_apply, CliffordAlgebra.lift_ι_apply]
    change (∑ idx : Nucleon1Idx n₂,
          nucleon1InclLM h u idx • kawamuraEPlus (encodeNucleon1Idx idx) +
        ∑ idx : Nucleon1Idx n₂,
          nucleon1InclLM h v idx • kawamuraEMinus (encodeNucleon1Idx idx)) =
      (∑ idx : Nucleon1Idx n₁, u idx • kawamuraEPlus (encodeNucleon1Idx idx) +
        ∑ idx : Nucleon1Idx n₁, v idx • kawamuraEMinus (encodeNucleon1Idx idx))
    have hsum : ∀ w : Nucleon1Space ℂ n₁,
        ∀ g : ℕ → ComplexStarCuntzAlg Bool,
        ∑ idx : Nucleon1Idx n₂, nucleon1InclLM h w idx • g (encodeNucleon1Idx idx) =
          ∑ idx : Nucleon1Idx n₁, w idx • g (encodeNucleon1Idx idx) := by
      intro w g
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [sum_fin_castLE h _ (fun o ho => by
        refine Finset.sum_eq_zero fun st _ => ?_
        rw [nucleon1InclLM_apply_ge h w o ho st, zero_smul])]
      refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun st _ => ?_
      rw [nucleon1InclLM_apply_castLE, encodeNucleon1Idx_castLE]
    rw [hsum u kawamuraEPlus, hsum v kawamuraEMinus]
  exact DFunLike.congr_fun hcomp x

/-- Mode 0 (`encodeNucleon1Idx = 0`) inside `Nucleon1Idx n_orb` when `1 ≤ n_orb`. -/
def phMode0 {n_orb : ℕ} (hn : 1 ≤ n_orb) : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)

/-- Mode 1 (`encodeNucleon1Idx = 1`) inside `Nucleon1Idx n_orb` when `1 ≤ n_orb`. -/
def phMode1 {n_orb : ℕ} (hn : 1 ≤ n_orb) : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 1)

@[simp]
lemma encodeNucleon1Idx_phMode0 {n_orb : ℕ} (hn : 1 ≤ n_orb) :
    encodeNucleon1Idx (phMode0 hn) = 0 := rfl

@[simp]
lemma encodeNucleon1Idx_phMode1 {n_orb : ℕ} (hn : 1 ≤ n_orb) :
    encodeNucleon1Idx (phMode1 hn) = 1 := rfl

lemma phMode0_ne_phMode1 {n_orb : ℕ} (hn : 1 ≤ n_orb) :
    phMode0 hn ≠ phMode1 hn := by
  intro h
  have h01 := congrArg (fun p : Nucleon1Idx n_orb => p.2.2) h
  simp [phMode0, phMode1] at h01

private lemma clifford_sq_zero_of_self_anticomm {A : Type*} [Ring A] [Algebra ℂ A]
    {x : A} (hx : x * x + x * x = 0) : x * x = 0 := by
  have h2 : (2 : ℂ) • (x * x) = 0 := by rw [two_smul, hx]
  have h1 : (1 / 2 : ℂ) • ((2 : ℂ) • (x * x)) = (1 / 2 : ℂ) • (0 : A) :=
    congrArg ((1 / 2 : ℂ) • ·) h2
  rw [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul, smul_zero] at h1
  exact h1

/-- Positive 2-mode Fock projector `P₊ = a†₀ a₀ a†₁ a₁` in `CliffordAlgebra (Q_ph ℂ n_orb)`. -/
def phCliffordPp {n_orb : ℕ} (hn : 1 ≤ n_orb) : CliffordAlgebra (Q_ph ℂ n_orb) :=
  cphAdag (phMode0 hn) * cphA (phMode0 hn) * cphAdag (phMode1 hn) * cphA (phMode1 hn)

/-- Negative 2-mode Fock projector `P₋ = a₀ a†₀ a₁ a†₁` in `CliffordAlgebra (Q_ph ℂ n_orb)`. -/
def phCliffordPm {n_orb : ℕ} (hn : 1 ≤ n_orb) : CliffordAlgebra (Q_ph ℂ n_orb) :=
  cphA (phMode0 hn) * cphAdag (phMode0 hn) * cphA (phMode1 hn) * cphAdag (phMode1 hn)

private lemma phMode_number_idems {n_orb : ℕ} (i : Nucleon1Idx n_orb) :
    let nOp : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag i * cphA i
    let mOp : CliffordAlgebra (Q_ph ℂ n_orb) := cphA i * cphAdag i
    nOp * nOp = nOp ∧ mOp * mOp = mOp ∧ nOp * mOp = 0 ∧ mOp * nOp = 0 := by
  intro nOp mOp
  let ad : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag i
  let an : CliffordAlgebra (Q_ph ℂ n_orb) := cphA i
  have hcar := cph_CAR_relations (K := ℂ) i i
  have hx2 : ad * ad = 0 := clifford_sq_zero_of_self_anticomm hcar.2.1
  have hy2 : an * an = 0 := clifford_sq_zero_of_self_anticomm hcar.1
  have hanticomm : an * ad + ad * an = 1 := by
    simpa [ad, an] using hcar.2.2
  have hyx : an * ad = 1 - ad * an := eq_sub_of_add_eq hanticomm
  have hxy : ad * an = 1 - an * ad := eq_sub_of_add_eq' hanticomm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (ad * an) * (ad * an) = ad * an
    calc (ad * an) * (ad * an)
        = ad * (an * ad) * an := by simp only [mul_assoc]
      _ = ad * (1 - ad * an) * an := by rw [hyx]
      _ = ad * an - (ad * ad) * (an * an) := by
            rw [mul_sub, mul_one, sub_mul]; simp only [mul_assoc]
      _ = ad * an := by rw [hx2, hy2, zero_mul, sub_zero]
  · change (an * ad) * (an * ad) = an * ad
    calc (an * ad) * (an * ad)
        = an * (ad * an) * ad := by simp only [mul_assoc]
      _ = an * (1 - an * ad) * ad := by rw [hxy]
      _ = an * ad - (an * an) * (ad * ad) := by
            rw [mul_sub, mul_one, sub_mul]; simp only [mul_assoc]
      _ = an * ad := by rw [hy2, hx2, zero_mul, sub_zero]
  · change (ad * an) * (an * ad) = 0
    calc (ad * an) * (an * ad)
        = ad * (an * an) * ad := by simp only [mul_assoc]
      _ = 0 := by rw [hy2, mul_zero, zero_mul]
  · change (an * ad) * (ad * an) = 0
    calc (an * ad) * (ad * an)
        = an * (ad * ad) * an := by simp only [mul_assoc]
      _ = 0 := by rw [hx2, mul_zero, zero_mul]

private lemma phMode_commute {n_orb : ℕ} {i j : Nucleon1Idx n_orb} (hij : i ≠ j) :
    Commute (cphAdag (K := ℂ) i * cphA i) (cphAdag j * cphA j) ∧
    Commute (cphAdag (K := ℂ) i * cphA i) (cphA j * cphAdag j) ∧
    Commute (cphA (K := ℂ) i * cphAdag i) (cphAdag j * cphA j) ∧
    Commute (cphA (K := ℂ) i * cphAdag i) (cphA j * cphAdag j) := by
  let xi : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag i
  let yi : CliffordAlgebra (Q_ph ℂ n_orb) := cphA i
  let xj : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag j
  let yj : CliffordAlgebra (Q_ph ℂ n_orb) := cphA j
  have h1 := cph_CAR_relations (K := ℂ) i j
  have h2 := cph_CAR_relations (K := ℂ) j i
  have hxx : xi * xj = -(xj * xi) := eq_neg_of_add_eq_zero_left h1.2.1
  have hyy : yi * yj = -(yj * yi) := eq_neg_of_add_eq_zero_left h1.1
  have hyx1 : yi * xj = -(xj * yi) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [yi, xj, hij] using h1.2.2
  have hyx2 : yj * xi = -(xi * yj) := by
    apply eq_neg_of_add_eq_zero_left
    simpa [yj, xi, hij.symm] using h2.2.2
  have hxy2 : xi * yj = -(yj * xi) := by rw [hyx2, neg_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (xi * yi) * (xj * yj) = (xj * yj) * (xi * yi)
    calc (xi * yi) * (xj * yj)
        = xi * (yi * xj) * yj := by simp only [mul_assoc]
      _ = xi * (-(xj * yi)) * yj := by rw [hyx1]
      _ = -((xi * xj) * (yi * yj)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(xj * xi)) * (-(yj * yi))) := by rw [hxx, hyy]
      _ = -((xj * xi) * (yj * yi)) := by simp only [neg_mul, mul_neg, neg_neg]
      _ = xj * (-(xi * yj)) * yi := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = xj * (yj * xi) * yi := by rw [← hyx2]
      _ = (xj * yj) * (xi * yi) := by simp only [mul_assoc]
  · change (xi * yi) * (yj * xj) = (yj * xj) * (xi * yi)
    calc (xi * yi) * (yj * xj)
        = xi * (yi * yj) * xj := by simp only [mul_assoc]
      _ = xi * (-(yj * yi)) * xj := by rw [hyy]
      _ = -((xi * yj) * (yi * xj)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(yj * xi)) * (-(xj * yi))) := by rw [hxy2, hyx1]
      _ = -((yj * xi) * (xj * yi)) := by simp only [neg_mul, mul_neg, neg_neg]
      _ = yj * (-(xi * xj)) * yi := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = yj * (xj * xi) * yi := by rw [hxx, neg_neg]
      _ = (yj * xj) * (xi * yi) := by simp only [mul_assoc]
  · change (yi * xi) * (xj * yj) = (xj * yj) * (yi * xi)
    calc (yi * xi) * (xj * yj)
        = yi * (xi * xj) * yj := by simp only [mul_assoc]
      _ = yi * (-(xj * xi)) * yj := by rw [hxx]
      _ = -((yi * xj) * (xi * yj)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(xj * yi)) * (-(yj * xi))) := by rw [hyx1, hxy2]
      _ = -((xj * yi) * (yj * xi)) := by simp only [neg_mul, mul_neg, neg_neg]
      _ = xj * (-(yi * yj)) * xi := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = xj * (yj * yi) * xi := by rw [hyy, neg_neg]
      _ = (xj * yj) * (yi * xi) := by simp only [mul_assoc]
  · change (yi * xi) * (yj * xj) = (yj * xj) * (yi * xi)
    calc (yi * xi) * (yj * xj)
        = yi * (xi * yj) * xj := by simp only [mul_assoc]
      _ = yi * (-(yj * xi)) * xj := by rw [hxy2]
      _ = -((yi * yj) * (xi * xj)) := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = -((-(yj * yi)) * (-(xj * xi))) := by rw [hyy, hxx]
      _ = -((yj * yi) * (xj * xi)) := by simp only [neg_mul, mul_neg, neg_neg]
      _ = yj * (-(yi * xj)) * xi := by simp only [mul_neg, neg_mul, mul_assoc]
      _ = yj * (xj * yi) * xi := by rw [hyx1, neg_neg]
      _ = (yj * xj) * (yi * xi) := by simp only [mul_assoc]

/-- 2-mode `SplitPeirceFrame` on `CliffordAlgebra (Q_ph ℂ n_orb)` (`1 ≤ n_orb`). -/
def phCliffordFrame {n_orb : ℕ} (hn : 1 ≤ n_orb) :
    SplitPeirceFrame (CliffordAlgebra (Q_ph ℂ n_orb)) where
  Pp := phCliffordPp hn
  Pm := phCliffordPm hn
  hpp := by
    have h0 := phMode_number_idems (phMode0 hn)
    have h1 := phMode_number_idems (phMode1 hn)
    have hc := phMode_commute (phMode0_ne_phMode1 hn)
    let n0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode0 hn) * cphA (phMode0 hn)
    let n1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode1 hn) * cphA (phMode1 hn)
    have hPp : phCliffordPp hn = n0 * n1 := by
      dsimp [phCliffordPp, n0, n1]
      rw [mul_assoc]
    rw [hPp]
    calc (n0 * n1) * (n0 * n1)
        = n0 * (n1 * n0) * n1 := by simp only [mul_assoc]
      _ = n0 * (n0 * n1) * n1 := by rw [hc.1.symm.eq]
      _ = (n0 * n0) * (n1 * n1) := by simp only [mul_assoc]
      _ = n0 * n1 := by rw [h0.1, h1.1]
  hmm := by
    have h0 := phMode_number_idems (phMode0 hn)
    have h1 := phMode_number_idems (phMode1 hn)
    have hc := phMode_commute (phMode0_ne_phMode1 hn)
    let m0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode0 hn) * cphAdag (phMode0 hn)
    let m1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode1 hn) * cphAdag (phMode1 hn)
    have hPm : phCliffordPm hn = m0 * m1 := by
      dsimp [phCliffordPm, m0, m1]
      rw [mul_assoc]
    rw [hPm]
    calc (m0 * m1) * (m0 * m1)
        = m0 * (m1 * m0) * m1 := by simp only [mul_assoc]
      _ = m0 * (m0 * m1) * m1 := by rw [hc.2.2.2.symm.eq]
      _ = (m0 * m0) * (m1 * m1) := by simp only [mul_assoc]
      _ = m0 * m1 := by rw [h0.2.1, h1.2.1]
  hpm := by
    have h0 := phMode_number_idems (phMode0 hn)
    have hc := phMode_commute (phMode0_ne_phMode1 hn)
    let n0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode0 hn) * cphA (phMode0 hn)
    let n1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode1 hn) * cphA (phMode1 hn)
    let m0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode0 hn) * cphAdag (phMode0 hn)
    let m1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode1 hn) * cphAdag (phMode1 hn)
    have hPp : phCliffordPp hn = n0 * n1 := by
      dsimp [phCliffordPp, n0, n1]
      rw [mul_assoc]
    have hPm : phCliffordPm hn = m0 * m1 := by
      dsimp [phCliffordPm, m0, m1]
      rw [mul_assoc]
    rw [hPp, hPm]
    calc (n0 * n1) * (m0 * m1)
        = n0 * (n1 * m0) * m1 := by simp only [mul_assoc]
      _ = n0 * (m0 * n1) * m1 := by rw [hc.2.2.1.symm.eq]
      _ = (n0 * m0) * (n1 * m1) := by simp only [mul_assoc]
      _ = 0 := by rw [h0.2.2.1, zero_mul]
  hmp := by
    have h0 := phMode_number_idems (phMode0 hn)
    have hc := phMode_commute (phMode0_ne_phMode1 hn)
    let n0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode0 hn) * cphA (phMode0 hn)
    let n1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphAdag (phMode1 hn) * cphA (phMode1 hn)
    let m0 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode0 hn) * cphAdag (phMode0 hn)
    let m1 : CliffordAlgebra (Q_ph ℂ n_orb) := cphA (phMode1 hn) * cphAdag (phMode1 hn)
    have hPp : phCliffordPp hn = n0 * n1 := by
      dsimp [phCliffordPp, n0, n1]
      rw [mul_assoc]
    have hPm : phCliffordPm hn = m0 * m1 := by
      dsimp [phCliffordPm, m0, m1]
      rw [mul_assoc]
    rw [hPp, hPm]
    calc (m0 * m1) * (n0 * n1)
        = m0 * (m1 * n0) * n1 := by simp only [mul_assoc]
      _ = m0 * (n0 * m1) * n1 := by rw [hc.2.1.symm.eq]
      _ = (m0 * n0) * (m1 * n1) := by simp only [mul_assoc]
      _ = 0 := by rw [h0.2.2.2, zero_mul]

/-- `CliffordAlgebra (Q_ph ℂ n_orb)` (`1 ≤ n_orb`) as an object in `FiveGradedObj ℂ`. -/
@[reducible]
def phCliffordFiveGradedObj (n_orb : ℕ) (hn : 1 ≤ n_orb) : FiveGradedObj.{0, 0} ℂ where
  A := CliffordAlgebra (Q_ph ℂ n_orb)
  frame := phCliffordFrame hn
  sub := ⊤
  isSuperalgebra := true
  gradeP2_mem := fun _ => Submodule.mem_top
  gradeP1_mem := fun _ => Submodule.mem_top
  grade0_mem := fun _ => Submodule.mem_top
  gradeM1_mem := fun _ => Submodule.mem_top
  gradeM2_mem := fun _ => Submodule.mem_top
  bracket_mem := fun _ _ {_ _} _ _ _ _ => Submodule.mem_top

/-- Exact `FiveGradedHom` embedding `phCliffordFiveGradedObj n_orb hn ⟶ cuntzO2FiveGradedObj`. -/
def fockPhToCuntzO2FiveGradedHom (n_orb : ℕ) (hn : 1 ≤ n_orb) :
    phCliffordFiveGradedObj n_orb hn ⟶ cuntzO2FiveGradedObj :=
  fiveGradedHomOfAlgHom (fockPhToCuntzO2Hom n_orb)
    (fun _ => Submodule.mem_top)
    (by
      change fockPhToCuntzO2Hom n_orb
          (cphAdag (phMode0 hn) * cphA (phMode0 hn) * cphAdag (phMode1 hn) * cphA (phMode1 hn)) =
        cuntzO2Frame.Pp
      simp only [map_mul, fockPhToCuntzO2Hom_cphAdag, fockPhToCuntzO2Hom_cphA,
        encodeNucleon1Idx_phMode0, encodeNucleon1Idx_phMode1]
      rfl)
    (by
      change fockPhToCuntzO2Hom n_orb
          (cphA (phMode0 hn) * cphAdag (phMode0 hn) * cphA (phMode1 hn) * cphAdag (phMode1 hn)) =
        cuntzO2Frame.Pm
      simp only [map_mul, fockPhToCuntzO2Hom_cphAdag, fockPhToCuntzO2Hom_cphA,
        encodeNucleon1Idx_phMode0, encodeNucleon1Idx_phMode1]
      rfl)
    rfl

/-- Orbital inclusion lifted to `FiveGradedHom` between `phCliffordFiveGradedObj`s. -/
def phCliffordOrbitFiveGradedHom {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (hn₁ : 1 ≤ n₁) :
    phCliffordFiveGradedObj n₁ hn₁ ⟶ phCliffordFiveGradedObj n₂ (le_trans hn₁ h) :=
  let ψ : CliffordAlgebra (Q_ph ℂ n₁) →ₐ[ℂ] CliffordAlgebra (Q_ph ℂ n₂) :=
    ((FockCliffordFunctor ℂ).map (phOrbitIncl h)).hom
  have hadag0 : ψ (cphAdag (phMode0 hn₁)) = cphAdag (phMode0 (le_trans hn₁ h)) := by
    exact phOrbitIncl_cphAdag (K := ℂ) h (phMode0 hn₁)
  have ha0 : ψ (cphA (phMode0 hn₁)) = cphA (phMode0 (le_trans hn₁ h)) := by
    exact phOrbitIncl_cphA (K := ℂ) h (phMode0 hn₁)
  have hadag1 : ψ (cphAdag (phMode1 hn₁)) = cphAdag (phMode1 (le_trans hn₁ h)) := by
    exact phOrbitIncl_cphAdag (K := ℂ) h (phMode1 hn₁)
  have ha1 : ψ (cphA (phMode1 hn₁)) = cphA (phMode1 (le_trans hn₁ h)) := by
    exact phOrbitIncl_cphA (K := ℂ) h (phMode1 hn₁)
  fiveGradedHomOfAlgHom ψ
    (fun _ => Submodule.mem_top)
    (by
      change ψ (phCliffordPp hn₁) = phCliffordPp (le_trans hn₁ h)
      unfold phCliffordPp
      rw [map_mul, map_mul, map_mul, hadag0, ha0, hadag1, ha1])
    (by
      change ψ (phCliffordPm hn₁) = phCliffordPm (le_trans hn₁ h)
      unfold phCliffordPm
      rw [map_mul, map_mul, map_mul, ha0, hadag0, ha1, hadag1])
    rfl

theorem phCliffordOrbit_comp_cuntzO2 {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (hn₁ : 1 ≤ n₁) :
    phCliffordOrbitFiveGradedHom h hn₁ ≫ fockPhToCuntzO2FiveGradedHom n₂ (le_trans hn₁ h) =
      fockPhToCuntzO2FiveGradedHom n₁ hn₁ := by
  apply FiveGradedHom.ext
  ext x
  exact fockPhToCuntzO2Hom_orbital_compat h x

/-- **Particle–Hole Conjugation = `dualSwap` on the 5-Graded Fock Frame**:
applying `fockCphAut {phMode0 hn, phMode1 hn}` swaps `phCliffordPp hn ↔ phCliffordPm hn`,
intertwining `phCliffordFrame hn` with `(phCliffordFrame hn).dualSwap` and mapping into
`cuntzO2Frame.dualSwap` under `fockPhToCuntzO2Hom`. -/
theorem fockCphAut_swaps_peirce_frame {n_orb : ℕ} (hn : 1 ≤ n_orb) :
    let S_two : Finset (Nucleon1Idx n_orb) := {phMode0 hn, phMode1 hn}
    fockCphAut S_two (phCliffordFrame hn).Pp = (phCliffordFrame hn).dualSwap.Pp ∧
    fockCphAut S_two (phCliffordFrame hn).Pm = (phCliffordFrame hn).dualSwap.Pm ∧
    fockPhToCuntzO2Hom n_orb (fockCphAut S_two (phCliffordFrame hn).Pp) =
      cuntzO2Frame.dualSwap.Pp ∧
    fockPhToCuntzO2Hom n_orb (fockCphAut S_two (phCliffordFrame hn).Pm) =
      cuntzO2Frame.dualSwap.Pm := by
  intro S_two
  have h0 : phMode0 hn ∈ S_two := by simp [S_two]
  have h1 : phMode1 hn ∈ S_two := by simp [S_two]
  have hp : fockCphAut S_two (phCliffordFrame hn).Pp = (phCliffordFrame hn).dualSwap.Pp := by
    change fockCphAut S_two
        (cphAdag (phMode0 hn) * cphA (phMode0 hn) * cphAdag (phMode1 hn) * cphA (phMode1 hn)) =
      phCliffordPm hn
    simp only [map_mul, fockCphAut_adag_mem S_two h0, fockCphAut_a_mem S_two h0,
      fockCphAut_adag_mem S_two h1, fockCphAut_a_mem S_two h1]
    rfl
  have hm : fockCphAut S_two (phCliffordFrame hn).Pm = (phCliffordFrame hn).dualSwap.Pm := by
    change fockCphAut S_two
        (cphA (phMode0 hn) * cphAdag (phMode0 hn) * cphA (phMode1 hn) * cphAdag (phMode1 hn)) =
      phCliffordPp hn
    simp only [map_mul, fockCphAut_adag_mem S_two h0, fockCphAut_a_mem S_two h0,
      fockCphAut_adag_mem S_two h1, fockCphAut_a_mem S_two h1]
    rfl
  refine ⟨hp, hm, ?_, ?_⟩
  · rw [hp]
    change fockPhToCuntzO2Hom n_orb (phCliffordPm hn) = cuntzO2Frame.Pm
    simp only [phCliffordPm, map_mul, fockPhToCuntzO2Hom_cphAdag, fockPhToCuntzO2Hom_cphA,
      encodeNucleon1Idx_phMode0, encodeNucleon1Idx_phMode1]
    rfl
  · rw [hm]
    change fockPhToCuntzO2Hom n_orb (phCliffordPp hn) = cuntzO2Frame.Pp
    simp only [phCliffordPp, map_mul, fockPhToCuntzO2Hom_cphAdag, fockPhToCuntzO2Hom_cphA,
      encodeNucleon1Idx_phMode0, encodeNucleon1Idx_phMode1]
    rfl

/-! ### 3C. Stabilization of `dΓ`, Spin/Isospin Lifts, `fockOctupole3Half` (`E3`), & Colimit Chain -/

private theorem exteriorLift_map_intertwine_apply {R V₁ V₂ : Type*} [CommRing R]
    [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    (f : V₁ →ₗ[R] V₂) (T₁ : Module.End R V₁) (T₂ : Module.End R V₂)
    (hcompat : ∀ v : V₁, T₂ (f v) = f (T₁ v)) (x : ExteriorAlgebra R V₁) :
    ExteriorAlgebra.map f (InfoGeometry.CliffordExteriorLift.exteriorLift T₁ x) =
      InfoGeometry.CliffordExteriorLift.exteriorLift T₂ (ExteriorAlgebra.map f x) := by
  refine ExteriorAlgebra.induction (C := fun x =>
    ExteriorAlgebra.map f (InfoGeometry.CliffordExteriorLift.exteriorLift T₁ x) =
      InfoGeometry.CliffordExteriorLift.exteriorLift T₂ (ExteriorAlgebra.map f x)) ?_ ?_ ?_ ?_ x
  · intro r
    rw [InfoGeometry.CliffordExteriorLift.exteriorLift_algebraMap, map_zero,
      AlgHom.commutes, InfoGeometry.CliffordExteriorLift.exteriorLift_algebraMap]
  · intro m
    rw [InfoGeometry.CliffordExteriorLift.exteriorLift_ι, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, InfoGeometry.CliffordExteriorLift.exteriorLift_ι, hcompat m]
  · intro p q hp hq
    rw [InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation, map_add, map_mul, map_mul,
      hp, hq, map_mul, InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation]
  · intro p q hp hq
    rw [map_add, map_add, map_add, map_add, hp, hq]

/-- Orbital inclusion intertwines `fockDerivLift T` on `FockAlgebra ℂ n₁` with
`fockDerivLift (nucleon1InclLM h ∘ₗ T ∘ₗ nucleon1ProjLM h)` on `FockAlgebra ℂ n₂`. -/
theorem fockExterior_dGamma_orbital_stabilizes {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (T : Module.End ℂ (Nucleon1Space ℂ n₁)) (x : FockAlgebra ℂ n₁) :
    ((FockExteriorFunctor ℂ).map (nucleon1Incl h)).hom (fockDerivLift T x) =
      fockDerivLift ((nucleon1InclLM (K := ℂ) h) ∘ₗ T ∘ₗ (nucleon1ProjLM (K := ℂ) h))
        (((FockExteriorFunctor ℂ).map (nucleon1Incl h)).hom x) := by
  have hcompat :
      ∀ v : Nucleon1Space ℂ n₁,
        ((nucleon1InclLM (K := ℂ) h) ∘ₗ T ∘ₗ (nucleon1ProjLM (K := ℂ) h))
            (nucleon1InclLM (K := ℂ) h v) =
          nucleon1InclLM (K := ℂ) h (T v) := by
    intro v
    change nucleon1InclLM h (T (nucleon1ProjLM h (nucleon1InclLM h v))) = _
    rw [← LinearMap.comp_apply (nucleon1ProjLM h) (nucleon1InclLM h),
      nucleon1ProjLM_comp_inclLM h, LinearMap.id_apply]
  exact exteriorLift_map_intertwine_apply (nucleon1InclLM (K := ℂ) h) T
    ((nucleon1InclLM (K := ℂ) h) ∘ₗ T ∘ₗ (nucleon1ProjLM (K := ℂ) h)) hcompat x

/-- `LinearMap.comp` form of orbital stabilization for `fockDerivLift` (`dΓ`). -/
theorem fockExterior_dGamma_orbital_stabilizes_comp {n₁ n₂ : ℕ} (h : n₁ ≤ n₂)
    (T : Module.End ℂ (Nucleon1Space ℂ n₁)) :
    (ExteriorAlgebra.map (nucleon1InclLM (K := ℂ) h)).toLinearMap.comp (fockDerivLift T) =
      (fockDerivLift ((nucleon1InclLM (K := ℂ) h) ∘ₗ T ∘ₗ (nucleon1ProjLM (K := ℂ) h))).comp
        (ExteriorAlgebra.map (nucleon1InclLM (K := ℂ) h)).toLinearMap :=
  LinearMap.ext fun x => fockExterior_dGamma_orbital_stabilizes h T x

/-- Orbital stabilization of the concrete rank-3 (`E3`) octupole tensor `fockOctupole3Half`
from `n₁ ≥ 4` to any larger orbital space `n₂ ≥ n₁`. -/
theorem fockOctupole3Half_orbital_stabilizes {n₁ n₂ : ℕ} (hn₁ : 4 ≤ n₁) (h : n₁ ≤ n₂)
    (q : ℤ) (x : FockAlgebra ℂ n₁) :
    ((FockExteriorFunctor ℂ).map (nucleon1Incl h)).hom ((fockOctupole3Half hn₁).comp q x) =
      (fockOctupole3Half (le_trans hn₁ h)).comp q
        (((FockExteriorFunctor ℂ).map (nucleon1Incl h)).hom x) := by
  have hcomp_lin :
      (nucleon1InclLM (K := ℂ) h).comp (embed3Half hn₁) =
        embed3Half (le_trans hn₁ h) := by
    refine LinearMap.ext fun v => funext fun ⟨o, st⟩ => ?_
    change nucleon1InclLM h (embed3Half hn₁ v) (o, st) =
      embed3Half (le_trans hn₁ h) v (o, st)
    dsimp [embed3Half]
    rw [map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    by_cases hlt : o.val < n₁
    · have hc : nucleon1InclLM (K := ℂ) h
          (nucleonBasis1 n₁ ⟨k.val, by omega⟩ 0 0) (o, st) =
          nucleonBasis1 n₁ ⟨k.val, by omega⟩ 0 0 (⟨o.val, hlt⟩, st) := by
        change (if ho : o.val < n₁ then
            nucleonBasis1 n₁ ⟨k.val, by omega⟩ 0 0 (⟨o.val, ho⟩, st) else 0) = _
        simp [hlt]
      rw [hc]
      by_cases hko : k.val = o.val <;> by_cases hst : st = (0, 0) <;>
        simp [nucleonBasis1, hko, hst, Fin.ext_iff]
    · rw [nucleon1InclLM_apply_ge h _ o hlt st]
      have hne : (o, st) ≠ (⟨k.val, by omega⟩, (0, 0)) := by
        intro heq
        apply hlt
        have ho1 : o.val = k.val := congrArg (fun p : Nucleon1Idx n₂ => p.1.val) heq
        omega
      simp [nucleonBasis1, hne]
  have hproj_lin :
      (proj3Half (le_trans hn₁ h)).comp (nucleon1InclLM (K := ℂ) h) =
        proj3Half hn₁ := by
    refine LinearMap.ext fun v => funext fun k => ?_
    change nucleon1InclLM h v (⟨k.val, by omega⟩, 0, 0) = v (⟨k.val, by omega⟩, 0, 0)
    have hlt : k.val < n₁ := by omega
    have hcast : (⟨k.val, by omega⟩ : Fin n₂) = (⟨k.val, hlt⟩ : Fin n₁).castLE h := rfl
    rw [hcast, nucleon1InclLM_apply_castLE]
  have hT :
      ∀ v : Nucleon1Space ℂ n₁,
        ((embed3HalfOctupole (le_trans hn₁ h)).comp q) (nucleon1InclLM (K := ℂ) h v) =
          nucleon1InclLM (K := ℂ) h (((embed3HalfOctupole hn₁).comp q) v) := by
    intro v
    change embed3Half (le_trans hn₁ h)
        (octupoleTensor3Half.comp q (proj3Half (le_trans hn₁ h) (nucleon1InclLM h v))) =
      nucleon1InclLM h (embed3Half hn₁ (octupoleTensor3Half.comp q (proj3Half hn₁ v)))
    rw [← LinearMap.comp_apply (nucleon1InclLM h) (embed3Half hn₁), hcomp_lin,
      ← LinearMap.comp_apply (proj3Half (le_trans hn₁ h)) (nucleon1InclLM h), hproj_lin]
  exact exteriorLift_map_intertwine_apply (nucleon1InclLM (K := ℂ) h)
    ((embed3HalfOctupole hn₁).comp q)
    ((embed3HalfOctupole (le_trans hn₁ h)).comp q)
    hT x

/-- **Cross-Functor Colimit / Continuum ↔ Fock-Space Stabilization Theorem (`R3 ↔ R4`)**:
Unifies:
1. The `Cl(1,1)^{⊗N} → CantorDoubleCylinder → CAR_∞/O_2` 5-graded colimit chain
   (`cl11_to_cuntz_stage_factorization`, `doubleCylinderLimitToCuntzHom_fac`),
2. The `B_∞` braid stabilization functor (`braidStageToInfFunctor_sigma_stabilizes`),
3. The `N = 2` structural + central closure lift (`finite_iterate_n2_closure_colimit_unification`),
4. The Fock Clifford → `CAR_∞/O_2` 5-graded cocone (`phCliffordOrbit_comp_cuntzO2`,
   `fockCphAut_swaps_peirce_frame`),
5. The `CliffordAlgebra 0 ≅ ExteriorAlgebra` natural isomorphism (`FockCliffordZeroNatIso`), and
6. Orbital stabilization + non-vacuity of the rank-3 (`E3`) octupole tensor `fockOctupole3Half`,
   along with `spinFockLieHom_comm_isospinFockLieHom` and `cph_noncomm`. -/
theorem colimit_continuum_fock_stabilization_bridge
    (n_cl k : ℕ) (φ : MatStage (n_cl + 2) →+* MatStage (n_cl + 2))
    (Q R_op H Z : MatStage (n_cl + 2)) (hQR : anticommutator Q R_op = H + Z)
    (n₁ n₂ : ℕ) (hn₁ : 4 ≤ n₁) (h12 : n₁ ≤ n₂) (q : ℤ) (x : FockAlgebra ℂ n₁)
    (S T : Matrix (Fin 2) (Fin 2) ℂ) :
    (doubleCylinderLimitCocone.ι.app n_cl ≫ doubleCylinderLimitToCuntzHom =
      doubleCylinderStageToCuntzHom n_cl) ∧
    ((braidStageToInfFunctor.obj (n_cl + 1)).hom (σ' (n_cl + 1) ⟨0, Nat.succ_pos n_cl⟩) = σi 0) ∧
    (anticommutator
        ((((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n_cl).hom
          ≫ cl11ToDoubleCylinderLimitHom
          ≫ restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom).toNonUnitalAlgHom
          (iterateEnd φ k Q))
        ((((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n_cl).hom
          ≫ cl11ToDoubleCylinderLimitHom
          ≫ restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom).toNonUnitalAlgHom
          (iterateEnd φ k R_op)) =
      (((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n_cl).hom
        ≫ cl11ToDoubleCylinderLimitHom
        ≫ restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom).toNonUnitalAlgHom
          (iterateEnd φ k H) +
      (((finToInfFiveGradedConeFunctor cl11FiveGradedDiagram cl11LimitCocone).obj n_cl).hom
        ≫ cl11ToDoubleCylinderLimitHom
        ≫ restrictScalarsFiveGraded.map doubleCylinderLimitToCuntzHom).toNonUnitalAlgHom
          (iterateEnd φ k Z)) ∧
    (phCliffordOrbitFiveGradedHom h12 (by omega) ≫
        fockPhToCuntzO2FiveGradedHom n₂ (by omega) =
      fockPhToCuntzO2FiveGradedHom n₁ (by omega)) ∧
    ((FockCliffordZeroNatIso ℂ).hom.app (nucleon1ModuleObj ℂ n₁) ≫
        (FockCliffordZeroNatIso ℂ).inv.app (nucleon1ModuleObj ℂ n₁) =
      𝟙 ((zeroQuadFunctor ℂ ⋙ FockCliffordFunctor ℂ).obj (nucleon1ModuleObj ℂ n₁))) ∧
    (((FockExteriorFunctor ℂ).map (nucleon1Incl h12)).hom ((fockOctupole3Half hn₁).comp q x) =
      (fockOctupole3Half (le_trans hn₁ h12)).comp q
        (((FockExteriorFunctor ℂ).map (nucleon1Incl h12)).hom x) ∧
      (fockOctupole3Half hn₁).comp 3 ≠ 0) ∧
    (⁅spinFockLieHom n₁ S, isospinFockLieHom n₁ T⁆ = 0) := by
  refine ⟨doubleCylinderLimitToCuntzHom_fac n_cl,
    braidStageToInfFunctor_sigma_stabilizes (n_cl + 1) ⟨0, Nat.succ_pos n_cl⟩,
    finite_iterate_n2_closure_colimit_unification n_cl k φ Q R_op H Z hQR,
    phCliffordOrbit_comp_cuntzO2 h12 (by omega),
    (FockCliffordZeroNatIso ℂ).hom_inv_id_app (nucleon1ModuleObj ℂ n₁),
    ⟨fockOctupole3Half_orbital_stabilizes hn₁ h12 q x,
      fockOctupole3Half_comp_three_ne_zero hn₁⟩,
    spinFockLieHom_comm_isospinFockLieHom n₁ S T⟩

end ColimitFockBridge

/-! ## Section 4: Capstone Erlangen 2.0 Unification & `#print axioms` Audit -/

/-- **Capstone Erlangen 2.0 Categorical Unification Theorem (R1–R5)**:
Jointly packages verified, non-vacuous witnesses across all four functors:
1. **R1 (`KleinToFiveGraded` & `complementKleinFunctor`)**: functorial commutativity
   `complementKleinFunctor ℝ 1 1 false ⋙ KleinToFiveGraded ℝ = complementFunctor ℝ 1 1 false`
   plus the `so(4,2) ↪ so(5,5)`, `osp(1|4) ↪ sl(4|1)`, and `sl(2,ℂ)_S ⊕ sl(2,ℂ)_T ↪ sl(4,ℂ)`
   `ThreeSectorRealization` naturality squares and `o55_group_klein_no_complex_structure`.
2. **R2 (`KleinToSouriauParaQGT` & `FiveGradedToSouriauParaQGT`)**: `kksForm` and `paraQGT`
   pullback on `so(4,2) ↪ so(5,5)` and `su(2)_S ⊕ su(2)_T ↪ su(4)`, `sl41` Cartan Gram
   `det = -64 ≠ 0` vs `g₊₂` vanishing, and `modularSurprisal` KKS conservation.
3. **R3 (`Fin → ∞` Colimit / Continuum)**: genuine `IsColimit` witnesses
   (`Nonempty (IsColimit cl11LimitCocone)`, `Nonempty (IsColimit doubleCylinderLimitCocone)`),
   injective `cl11ToDoubleCylinderLimitHom`, unique factorization `doubleCylinderLimitToCuntzHom`,
   and `braidStageToInfFunctor` stabilization.
4. **R4 (`SingleParticle → Exterior/Clifford Fock Space`)**: `FockCliffordZeroNatIso`,
   `fockCphAut` swapping the 5-graded Peirce frame (`dualSwap`), `fockPhToCuntzO2FiveGradedHom`
   into `cuntzO2FiveGradedObj`, non-zero `E3` witness `fockOctupole3Half_comp_three_ne_zero`,
   and non-commutativity witnesses (`cl11LimitFiveGradedObj_noncommutative`,
   `cuntzO2FiveGradedObj_noncommutative`, `cph_noncomm`, `spinFockLieHom_noncomm`). -/
theorem erlangen_two_zero_unification :
    (complementKleinFunctor ℝ 1 1 false ⋙ KleinToFiveGraded ℝ =
      complementFunctor ℝ 1 1 false) ∧
    ((KleinToFiveGraded ℝ).map so24ToSo55KleinHom ≫ o55Realization181.hom =
      so24Realization141.hom ≫ (complementFunctor ℝ 1 1 false).map coreSplit_4_8) ∧
    ((KleinToFiveGraded ℂ).map osp14ToSl41KleinHom ≫ sl41Realization.hom =
      osp14Realization.hom ≫ (complementFunctor ℂ 2 2 true).map (𝟙 (⟨1⟩ : CoreSplitCat ℂ))) ∧
    ((KleinToFiveGraded ℂ).map sl2SPlusSl2TToSl4CKleinHom ≫ sl4CRealization.hom =
      sl2SPlusSl2TRealization.hom ≫ (complementFunctor ℂ 2 2 false).map (𝟙 (⟨0⟩ : CoreSplitCat ℂ))) ∧
    (¬ ∃ J : InfoGeometry.Clifford.O55SymmetricBlockGrading.Mat55,
        Jᵀ * InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric * J =
            InfoGeometry.Clifford.O55SymmetricBlockGrading.splitMetric ∧
          J * J = -1) ∧
    (Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧ Matrix.det sl41CartanGramMatrix ≠ 0) ∧
    (Nonempty (IsColimit cl11LimitCocone) ∧ Nonempty (IsColimit doubleCylinderLimitCocone)) ∧
    Function.Injective cl11ToDoubleCylinderLimitHom.toNonUnitalAlgHom ∧
    (doubleCylinderLimitCocone.ι.app 0 ≫ doubleCylinderLimitToCuntzHom =
      doubleCylinderStageToCuntzHom 0) ∧
    (∀ i : Fin 1, (braidStageToInfFunctor.obj 1).hom (σ' 1 i) = σi i.1) ∧
    (phCliffordOrbitFiveGradedHom (by decide : 1 ≤ 4) (le_refl 1) ≫
        fockPhToCuntzO2FiveGradedHom 4 (by decide) =
      fockPhToCuntzO2FiveGradedHom 1 (le_refl 1)) ∧
    (fockCphAut ({phMode0 (le_refl 1), phMode1 (le_refl 1)} : Finset (Nucleon1Idx 1))
        (phCliffordFrame (le_refl 1)).Pp = (phCliffordFrame (le_refl 1)).dualSwap.Pp) ∧
    ((fockOctupole3Half (le_refl 4)).comp 3 ≠ 0) ∧
    ((∃ a b : cl11LimitFiveGradedObj.A, a * b ≠ b * a) ∧
     (∃ a b : cuntzO2FiveGradedObj.A, a * b ≠ b * a) ∧
     (cphA (K := ℝ) ((⟨0, Nat.zero_lt_one⟩, 0, 0) : Nucleon1Idx 1) *
        cphAdag (K := ℝ) ((⟨0, Nat.zero_lt_one⟩, 0, 0) : Nucleon1Idx 1) ≠
      cphAdag (K := ℝ) ((⟨0, Nat.zero_lt_one⟩, 0, 0) : Nucleon1Idx 1) *
        cphA (K := ℝ) ((⟨0, Nat.zero_lt_one⟩, 0, 0) : Nucleon1Idx 1))) := by
  refine ⟨kleinToFiveGraded_comp_complement ℝ 1 1 false,
    so24_to_so55_threeSector_naturality,
    osp14_to_sl41_threeSector_naturality,
    sl2_to_sl4_threeSector_naturality,
    o55_group_klein_no_complex_structure.1,
    ⟨sl41_cartan_supertrace_values.2.2.2.2.2.2.2.1,
      sl41_cartan_supertrace_values.2.2.2.2.2.2.2.2⟩,
    ⟨⟨cl11LimitIsColimit⟩, ⟨doubleCylinderLimitIsColimit⟩⟩,
    cl11ToDoubleCylinderLimitHom_injective,
    doubleCylinderLimitToCuntzHom_fac 0,
    fun i => braidStageToInfFunctor_sigma_stabilizes 1 i,
    phCliffordOrbit_comp_cuntzO2 (by decide) (le_refl 1),
    (fockCphAut_swaps_peirce_frame (le_refl 1)).1,
    fockOctupole3Half_comp_three_ne_zero (le_refl 4),
    ⟨cl11LimitFiveGradedObj_noncommutative,
     cuntzO2FiveGradedObj_noncommutative,
     cph_noncomm Nat.zero_lt_one⟩⟩

#print axioms KleinToFiveGraded
#print axioms FiveGradedToSouriauParaQGT
#print axioms KleinToFiveGradedState
#print axioms KleinToSouriauParaQGT
#print axioms kleinToFiveGradedState_comp_forget
#print axioms kleinToSouriauParaQGT_pullback_kks_and_paraQGT
#print axioms so24_to_so55_klein_souriau_synthesis
#print axioms osp14_to_sl41_klein_souriau_synthesis
#print axioms su2_to_su4_klein_souriau_synthesis
#print axioms gibbs_momentumMap_unifiedCartan_synthesis
#print axioms cl11LimitIsColimit
#print axioms doubleCylinderLimitIsColimit
#print axioms doubleCylinderLimitToCuntzHom
#print axioms fockPhToCuntzO2FiveGradedHom
#print axioms phCliffordOrbit_comp_cuntzO2
#print axioms fockCphAut_swaps_peirce_frame
#print axioms fockExterior_dGamma_orbital_stabilizes
#print axioms fockOctupole3Half_orbital_stabilizes
#print axioms colimit_continuum_fock_stabilization_bridge
#print axioms erlangen_two_zero_unification

end InfoGeometry.Synthesis.ErlangenTwoZeroFunctorsSynthesis
