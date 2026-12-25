/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.CategoryTheory.NatTrans
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.GroupTheory.GroupAction.Quotient
import InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Synthesis.FiveGradedPart2Invariants
import InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Canonical.SouriauKKSForm
import InfoGeometry.Thermo.RealPhaseSouriauMetriplectic

/-!
# Functor `FiveGraded → SouriauParaQGT` and Momentum-Map / Para-QGT Naturality

This module implements the categorical and invariant bridge from 5-graded superalgebras
to Souriau Para-Kähler Quantum Geometric Tensor structures:

1. **`SouriauParaQGTObj`, `SouriauParaQGTHom`, `Category`, `toParaKahlerDouble`, `ofGibbs`**:
   Objects `(A, g, μ, metricForm)` over `R` with `metric_symm` scoped to `g`, derived
   `kksForm x y := μ (x * y - y * x)`, morphisms preserving `g`, `μ`, and `metricForm`
   with derived `pullback_kks_and_paraQGT`, `toParaKahlerDouble` on `S.g × S.g`, and
   `SouriauParaQGTObj.ofGibbs` bridging directly to `gibbsFlowParaKahler`,
   `gibbsFlow_readout_eq_paraQGT`, and `massieu_and_flow_compatibility`.

2. **`FiveGradedStateObj` & `FiveGradedToSouriauParaQGT`**:
   Extends `FiveGradedObj.{uR, uA} R` with `(μ, metricForm)` and constructs the functor
   `FiveGradedToSouriauParaQGT : FiveGradedStateObj.{uR, uA} R ⥤ SouriauParaQGTObj.{uR, uA} R`.

3. **Covariant `CoreSplitCat` Transport & `g₀` vs `g₊₂` Supertrace Split**:
   Proves `noetherDual (U ρ V) (U X V) = noetherDual ρ X` and
   `superNoetherDual Γ₅_m (U ρ V) (U X V) = superNoetherDual Γ₅_n ρ X` from `f.split`
   alone, and pairs `sl41CartanGramMatrix` (`det = -64 ≠ 0`) with
   `gradeP2_supertrace_mul_eq_zero` and `gp2_supertrace_vanishing_all_families`.

4. **Momentum Map `μ : G ⧸ H → g^*` Naturality**:
   Models `G`-equivariance as a `CategoryTheory.NatTrans` on `SingleObj G ⥤ Type*`
   (`μ (g • x) = Ad^*(g) (μ x)`), together with cross-morphism pullback naturality
   `φ^*(μ₂ (φ_orbit x)) = μ₁ x` on unital equivariant maps and `CoreSplitHom` embeddings.

5. **Modular Surprisal `S_mod = K(β) - Ψ(β)·1`**:
   Proves `modularSurprisal K ψ ∈ centralizer {K}`, annihilation of `kksForm` when
   `Commute ρ K`, and identification with `-surprisalObservable` in `RealMatrixGibbs`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FiveGradedSouriauParaQGTFunctor

open CategoryTheory
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator
open InfoGeometry.Algebra
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Synthesis.FiveGradedPart2Invariants
open InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo
open InfoGeometry.Thermo.RealMatrixGibbs

universe uR uA uN uG

private lemma nua_map_sub' {R : Type uR} [CommRing R] {A B : Type uA} [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (φ : A →ₙₐ[R] B) (x y : A) :
    φ (x - y) = φ x - φ y :=
  eq_sub_of_add_eq (by rw [← map_add, sub_add_cancel])

/-! ## Section 1: `SouriauParaQGTObj`, `SouriauParaQGTHom`, `toParaKahlerDouble`, & `ofGibbs` -/

/-- Object of the Souriau Para-Kähler QGT category over a commutative ring `R`,
carrying an ambient associative algebra `A`, Lie/observable carrier `g : Submodule R A`,
momentum covector `μ : A →ₗ[R] R`, and bilinear metric `metricForm` symmetric on `g`. -/
structure SouriauParaQGTObj (R : Type uR) [CommRing R] where
  A : Type uA
  [ringInst : Ring A]
  [algInst : Algebra R A]
  g : Submodule R A
  μ : A →ₗ[R] R
  metricForm : LinearMap.BilinForm R A
  metric_symm : ∀ x ∈ g, ∀ y ∈ g, metricForm x y = metricForm y x

attribute [instance] SouriauParaQGTObj.ringInst SouriauParaQGTObj.algInst

namespace SouriauParaQGTObj

section BasicForms

variable {R : Type uR} [CommRing R] (S : SouriauParaQGTObj.{uR, uA} R)

/-- Derived algebraic Kirillov–Kostant–Souriau 2-form `ω_{KKS}(x, y) := μ([x, y])`. -/
def kksForm (x y : S.A) : R :=
  S.μ (x * y - y * x)

@[simp]
lemma kksForm_self (x : S.A) : S.kksForm x x = 0 := by
  simp [kksForm]

theorem kksForm_skew (x y : S.A) : S.kksForm x y = -S.kksForm y x := by
  unfold kksForm
  have hneg : x * y - y * x = -(y * x - x * y) := by
    rw [neg_sub]
  rw [hneg, S.μ.map_neg]

lemma kksForm_add_left (x₁ x₂ y : S.A) :
    S.kksForm (x₁ + x₂) y = S.kksForm x₁ y + S.kksForm x₂ y := by
  unfold kksForm
  have h : (x₁ + x₂) * y - y * (x₁ + x₂) = (x₁ * y - y * x₁) + (x₂ * y - y * x₂) := by
    rw [add_mul, mul_add]
    abel
  rw [h, S.μ.map_add]

lemma kksForm_add_right (x y₁ y₂ : S.A) :
    S.kksForm x (y₁ + y₂) = S.kksForm x y₁ + S.kksForm x y₂ := by
  unfold kksForm
  have h : x * (y₁ + y₂) - (y₁ + y₂) * x = (x * y₁ - y₁ * x) + (x * y₂ - y₂ * x) := by
    rw [mul_add, add_mul]
    abel
  rw [h, S.μ.map_add]

lemma kksForm_smul_left (r : R) (x y : S.A) :
    S.kksForm (r • x) y = r * S.kksForm x y := by
  unfold kksForm
  have h : (r • x) * y - y * (r • x) = r • (x * y - y * x) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  rw [h, S.μ.map_smul, smul_eq_mul]

lemma kksForm_smul_right (r : R) (x y : S.A) :
    S.kksForm x (r • y) = r * S.kksForm x y := by
  unfold kksForm
  have h : x * (r • y) - (r • y) * x = r • (x * y - y * x) := by
    rw [mul_smul_comm, smul_mul_assoc, smul_sub]
  rw [h, S.μ.map_smul, smul_eq_mul]

/-- The derived KKS 2-form packaged as a `LinearMap.BilinForm R S.A`. -/
def kksBilin : LinearMap.BilinForm R S.A :=
  LinearMap.mk₂ R S.kksForm
    S.kksForm_add_left
    S.kksForm_smul_left
    S.kksForm_add_right
    S.kksForm_smul_right

@[simp]
lemma kksBilin_apply (x y : S.A) : S.kksBilin x y = S.kksForm x y := rfl

end BasicForms

section RealDouble

variable (S : SouriauParaQGTObj.{0, uA} ℝ)

/-- Para-Kähler double on `S.g × S.g` built from the restricted symmetric metric
`S.metricForm.restrict S.g` and the restricted skew KKS form `S.kksBilin.restrict S.g`. -/
def toParaKahlerDouble : ParaKahlerDatum ℝ (S.g × S.g) :=
  paraKahlerDouble (S.metricForm.restrict S.g) (S.kksBilin.restrict S.g)

private lemma restrict_metric_symm (x y : S.g) :
    (S.metricForm.restrict S.g) x y = (S.metricForm.restrict S.g) y x :=
  S.metric_symm x.1 x.2 y.1 y.2

private lemma restrict_kks_skew (x y : S.g) :
    (S.kksBilin.restrict S.g) x y = -(S.kksBilin.restrict S.g) y x :=
  S.kksForm_skew x.1 y.1

/-- Pulling `S.toParaKahlerDouble.metric` back along `solder` recovers `S.metricForm` on `S.g`. -/
theorem toParaKahlerDouble_solder_metric (x y : S.g) :
    S.toParaKahlerDouble.metric (solder x) (solder y) = S.metricForm x.1 y.1 :=
  solder_metric (S.metricForm.restrict S.g) (S.kksBilin.restrict S.g)
    S.restrict_metric_symm S.restrict_kks_skew x y

/-- Pulling `S.toParaKahlerDouble.paraBerryTwoForm` back along `solder` recovers `S.kksForm` on `S.g`. -/
theorem toParaKahlerDouble_solder_twoForm (x y : S.g) :
    S.toParaKahlerDouble.paraBerryTwoForm (solder x) (solder y) = S.kksForm x.1 y.1 :=
  solder_twoForm (S.metricForm.restrict S.g) (S.kksBilin.restrict S.g)
    S.restrict_metric_symm S.restrict_kks_skew x y

/-- The soldered `paraQGT` on `S.toParaKahlerDouble` has real part `S.metricForm`
and split part `S.kksForm`. -/
theorem toParaKahlerDouble_solder_paraQGT (x y : S.g) :
    (paraQGT S.toParaKahlerDouble (solder x) (solder y)).re = S.metricForm x.1 y.1 ∧
    (paraQGT S.toParaKahlerDouble (solder x) (solder y)).ep = S.kksForm x.1 y.1 :=
  solder_paraQGT (S.metricForm.restrict S.g) (S.kksBilin.restrict S.g)
    S.restrict_metric_symm S.restrict_kks_skew x y

end RealDouble

end SouriauParaQGTObj

/-- Morphism of `SouriauParaQGTObj R`: a non-unital `R`-algebra homomorphism preserving `g`
and pulling back both `μ` and `metricForm` on `g`. -/
structure SouriauParaQGTHom {R : Type uR} [CommRing R]
    (S₁ S₂ : SouriauParaQGTObj.{uR, uA} R) where
  toNonUnitalAlgHom : S₁.A →ₙₐ[R] S₂.A
  map_g : ∀ {x : S₁.A}, x ∈ S₁.g → toNonUnitalAlgHom x ∈ S₂.g
  pullback_mu : ∀ x ∈ S₁.g, S₂.μ (toNonUnitalAlgHom x) = S₁.μ x
  pullback_metric : ∀ x ∈ S₁.g, ∀ y ∈ S₁.g,
    S₂.metricForm (toNonUnitalAlgHom x) (toNonUnitalAlgHom y) = S₁.metricForm x y

namespace SouriauParaQGTHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {S₁ S₂ : SouriauParaQGTObj.{uR, uA} R} {f g : SouriauParaQGTHom S₁ S₂}
    (h : f.toNonUnitalAlgHom = g.toNonUnitalAlgHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `SouriauParaQGTObj R`. -/
def id (S : SouriauParaQGTObj.{uR, uA} R) : SouriauParaQGTHom S S where
  toNonUnitalAlgHom := NonUnitalAlgHom.id R S.A
  map_g := fun hx => hx
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- Composition of morphisms in `SouriauParaQGTObj R`. -/
def comp {S₁ S₂ S₃ : SouriauParaQGTObj.{uR, uA} R}
    (f : SouriauParaQGTHom S₁ S₂) (g : SouriauParaQGTHom S₂ S₃) :
    SouriauParaQGTHom S₁ S₃ where
  toNonUnitalAlgHom := g.toNonUnitalAlgHom.comp f.toNonUnitalAlgHom
  map_g := fun hx => g.map_g (f.map_g hx)
  pullback_mu := fun x hx => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [g.pullback_mu _ (f.map_g hx), f.pullback_mu x hx]
  pullback_metric := fun x hx y hy => by
    simp only [NonUnitalAlgHom.comp_apply]
    rw [g.pullback_metric _ (f.map_g hx) _ (f.map_g hy), f.pullback_metric x hx y hy]

/-- Pullback of the derived `kksForm` along any `SouriauParaQGTHom` whenever `[x, y] ∈ S₁.g`. -/
theorem pullback_kksForm {S₁ S₂ : SouriauParaQGTObj.{uR, uA} R}
    (f : SouriauParaQGTHom S₁ S₂) {x y : S₁.A} (hcomm : x * y - y * x ∈ S₁.g) :
    S₂.kksForm (f.toNonUnitalAlgHom x) (f.toNonUnitalAlgHom y) = S₁.kksForm x y := by
  unfold SouriauParaQGTObj.kksForm
  rw [← map_mul, ← map_mul, ← nua_map_sub']
  exact f.pullback_mu (x * y - y * x) hcomm

/-- Pullback of both `kksForm` and the soldered `paraQGT` tensor along a real
`SouriauParaQGTHom` whenever `[x, y] ∈ S₁.g`. -/
theorem pullback_kks_and_paraQGT {S₁ S₂ : SouriauParaQGTObj.{0, uA} ℝ}
    (f : SouriauParaQGTHom S₁ S₂) {x y : S₁.A}
    (hx : x ∈ S₁.g) (hy : y ∈ S₁.g) (hcomm : x * y - y * x ∈ S₁.g) :
    S₂.kksForm (f.toNonUnitalAlgHom x) (f.toNonUnitalAlgHom y) = S₁.kksForm x y ∧
    paraQGT S₂.toParaKahlerDouble
        (solder ⟨f.toNonUnitalAlgHom x, f.map_g hx⟩)
        (solder ⟨f.toNonUnitalAlgHom y, f.map_g hy⟩) =
      paraQGT S₁.toParaKahlerDouble (solder ⟨x, hx⟩) (solder ⟨y, hy⟩) := by
  have hkks := f.pullback_kksForm hcomm
  have hq1 := S₁.toParaKahlerDouble_solder_paraQGT ⟨x, hx⟩ ⟨y, hy⟩
  have hq2 := S₂.toParaKahlerDouble_solder_paraQGT
    ⟨f.toNonUnitalAlgHom x, f.map_g hx⟩ ⟨f.toNonUnitalAlgHom y, f.map_g hy⟩
  refine ⟨hkks, ?_⟩
  cases hL : paraQGT S₁.toParaKahlerDouble (solder ⟨x, hx⟩) (solder ⟨y, hy⟩) with
  | mk re1 ep1 =>
    cases hR : paraQGT S₂.toParaKahlerDouble
        (solder ⟨f.toNonUnitalAlgHom x, f.map_g hx⟩)
        (solder ⟨f.toNonUnitalAlgHom y, f.map_g hy⟩) with
    | mk re2 ep2 =>
      rw [hL] at hq1
      rw [hR] at hq2
      dsimp at hq1 hq2
      have hre : re2 = re1 := by
        rw [hq2.1, hq1.1]
        exact f.pullback_metric x hx y hy
      have hep : ep2 = ep1 := by
        rw [hq2.2, hq1.2]
        exact hkks
      rw [hre, hep]

end SouriauParaQGTHom

/-- Native Mathlib `CategoryTheory.Category` instance on `SouriauParaQGTObj R`. -/
instance instCategorySouriauParaQGTObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (SouriauParaQGTObj.{uR, uA} R) where
  Hom S₁ S₂ := SouriauParaQGTHom S₁ S₂
  id S := SouriauParaQGTHom.id S
  comp f g := SouriauParaQGTHom.comp f g
  id_comp _ := by
    apply SouriauParaQGTHom.ext
    ext x
    rfl
  comp_id _ := by
    apply SouriauParaQGTHom.ext
    ext x
    rfl
  assoc _ _ _ := by
    apply SouriauParaQGTHom.ext
    ext x
    rfl

/-! ### Real `observables J` Constructor `SouriauParaQGTObj.ofGibbs` & Flow Bridge -/

section GibbsBridge

variable {n α : Type} [Fintype n] [DecidableEq n] [Fintype α]

/-- Real `SouriauParaQGTObj` built on `Matrix n n ℝ` with observable carrier `observables J`,
momentum covector `noetherDual (RealMatrixGibbs.density K)`, and Onsager metric bilinear form
`Tr(X * gibbsOnsager K L Y)` (symmetric on `observables J` by `gibbsOnsagerForm_symm`). -/
def SouriauParaQGTObj.ofGibbs
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (L : α → Matrix n n ℝ) : SouriauParaQGTObj.{0, 0} ℝ where
  A := Matrix n n ℝ
  g := observables J
  μ := noetherDual (RealMatrixGibbs.density K)
  metricForm :=
    LinearMap.mk₂ ℝ
      (fun X Y => Matrix.trace (X * gibbsOnsager K L Y))
      (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add])
      (fun r X Y => by rw [smul_mul_assoc, Matrix.trace_smul])
      (fun X Y₁ Y₂ => by rw [map_add, mul_add, Matrix.trace_add])
      (fun r X Y => by rw [map_smul, Matrix.mul_smul, Matrix.trace_smul])
  metric_symm := fun X hX Y hY => by
    have _ := hJ
    exact gibbsOnsagerForm_symm K J L hK ⟨X, hX⟩ ⟨Y, hY⟩

@[simp]
theorem ofGibbs_metric_eq_gibbsOnsagerForm
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (L : α → Matrix n n ℝ) (A B : observables J) :
    (SouriauParaQGTObj.ofGibbs K J hJ hK L).metricForm (A : Matrix n n ℝ) (B : Matrix n n ℝ) =
      gibbsOnsagerForm K J L A B := rfl

theorem ofGibbs_kksForm_generator_eq_gibbsSouriauForm
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (L : α → Matrix n n ℝ) (A B : observables J) :
    (SouriauParaQGTObj.ofGibbs K J hJ hK L).kksForm
        (generator J (A : Matrix n n ℝ)) (B : Matrix n n ℝ) =
      gibbsSouriauForm K J hJ A B := by
  have hJB : Commute J (B : Matrix n n ℝ) := ((mem_observables_iff J _).mp B.2).2
  have hcomm : generator J (A : Matrix n n ℝ) * (B : Matrix n n ℝ) -
      (B : Matrix n n ℝ) * generator J (A : Matrix n n ℝ) =
      phaseBracket J (A : Matrix n n ℝ) (B : Matrix n n ℝ) := by
    change -(J * (A : Matrix n n ℝ)) * (B : Matrix n n ℝ) -
        (B : Matrix n n ℝ) * (-(J * (A : Matrix n n ℝ))) =
      -(J * ((A : Matrix n n ℝ) * (B : Matrix n n ℝ) - (B : Matrix n n ℝ) * (A : Matrix n n ℝ)))
    have hB : (B : Matrix n n ℝ) * (J * (A : Matrix n n ℝ)) =
        J * ((B : Matrix n n ℝ) * (A : Matrix n n ℝ)) := by
      calc
        (B : Matrix n n ℝ) * (J * (A : Matrix n n ℝ))
          = ((B : Matrix n n ℝ) * J) * (A : Matrix n n ℝ) := by rw [mul_assoc]
        _ = (J * (B : Matrix n n ℝ)) * (A : Matrix n n ℝ) := by rw [hJB.symm.eq]
        _ = J * ((B : Matrix n n ℝ) * (A : Matrix n n ℝ)) := by rw [mul_assoc]
    rw [neg_mul, mul_neg, sub_neg_eq_add, hB]
    noncomm_ring
  change noetherDual (RealMatrixGibbs.density K)
      (generator J (A : Matrix n n ℝ) * (B : Matrix n n ℝ) -
        (B : Matrix n n ℝ) * generator J (A : Matrix n n ℝ)) =
    Matrix.trace (RealMatrixGibbs.density K * phaseBracket J (A : Matrix n n ℝ) (B : Matrix n n ℝ))
  rw [hcomm, noetherDual_apply]
  rfl

/-- Bridge connecting `SouriauParaQGTObj.ofGibbs` to `gibbsFlowParaKahler`,
`gibbsFlow_readout_eq_paraQGT`, `gibbsFlow_metric_pullback`, and `gibbsFlow_kks_pullback`. -/
theorem ofGibbs_bridge_gibbsFlow_readout
    [Nonempty n]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (hJK : Commute J K) (L : α → Matrix n n ℝ) (H A : observables J) :
    let S := SouriauParaQGTObj.ofGibbs K J hJ hK L
    ((paraQGT S.toParaKahlerDouble (solder A) (solder H)).re =
        (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A) (solder H)).re) ∧
    (S.kksForm (generator J (A : Matrix n n ℝ)) (H : Matrix n n ℝ) =
        (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A) (solder H)).ep) ∧
    (Matrix.trace ((A : Matrix n n ℝ) *
        gibbsMetriplecticField K (generator J (H : Matrix n n ℝ)) L) =
      (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A) (solder H)).ep +
        (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A)
          (solder (surprisalObservable K J hK hJK))).re) ∧
    (Matrix.trace ((A : Matrix n n ℝ) *
        gibbsMetriplecticField K (generator J (H : Matrix n n ℝ)) L) =
      S.kksForm (generator J (A : Matrix n n ℝ)) (H : Matrix n n ℝ) +
        (paraQGT S.toParaKahlerDouble (solder A)
          (solder (surprisalObservable K J hK hJK))).re) := by
  intro S
  have hSre : ∀ X Y : observables J,
      (paraQGT S.toParaKahlerDouble (solder X) (solder Y)).re =
        (paraQGT (gibbsFlowParaKahler K J hJ L) (solder X) (solder Y)).re := by
    intro X Y
    have h1 := (S.toParaKahlerDouble_solder_paraQGT X Y).1
    have h2 := gibbsFlow_metric_pullback K J hJ L hK X Y
    rw [paraQGT_re]
    exact h1.trans h2.symm
  have hSep : (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A) (solder H)).ep =
      S.kksForm (generator J (A : Matrix n n ℝ)) (H : Matrix n n ℝ) := by
    have h2 := gibbsFlow_kks_pullback K J hJ L hK A H
    rw [paraQGT_ep, h2]
    exact (ofGibbs_kksForm_generator_eq_gibbsSouriauForm K J hJ hK L A H).symm
  have hread := gibbsFlow_readout_eq_paraQGT K J hJ L hK hJK H A
  refine ⟨hSre A H, hSep.symm, hread, ?_⟩
  rw [hread, hSep, hSre A (surprisalObservable K J hK hJK)]

/-- Bridge connecting `SouriauParaQGTObj.ofGibbs` to `massieu_and_flow_compatibility`:
the Massieu derivative is `S₀.μ A` and the expectation derivative is the `ofGibbs`
Para-QGT / KKS readout. -/
theorem ofGibbs_bridge_massieu_and_flow_compatibility
    [Nonempty n]
    (K : ℝ → Matrix n n ℝ) (J : Matrix n n ℝ) (hJ : star J = -J) (L : α → Matrix n n ℝ)
    (A : observables J) (hA : HasDerivAt K (A : Matrix n n ℝ) 0)
    (hZ : RealMatrixGibbs.partition (K 0) ≠ 0)
    (hK : IsSelfAdjoint (K 0)) (hJK : Commute J (K 0))
    (H O : observables J)
    (hR : HasDerivAt (fun s => RealMatrixGibbs.density (K s))
      (gibbsMetriplecticField (K 0) (generator J (H : Matrix n n ℝ)) L) 0) :
    let S₀ := SouriauParaQGTObj.ofGibbs (K 0) J hJ hK L
    HasDerivAt (fun s => RealMatrixGibbs.massieu (K s)) (S₀.μ (A : Matrix n n ℝ)) 0 ∧
      HasDerivAt (fun s => RealMatrixGibbs.expectation (K s) (O : Matrix n n ℝ))
        (S₀.kksForm (generator J (O : Matrix n n ℝ)) (H : Matrix n n ℝ) +
          (paraQGT S₀.toParaKahlerDouble (solder O)
            (solder (surprisalObservable (K 0) J hK hJK))).re) 0 := by
  intro S₀
  have hcompat := massieu_and_flow_compatibility K J hJ L A hA hZ hK hJK H O hR
  refine ⟨hcompat.1, ?_⟩
  have hbridge := ofGibbs_bridge_gibbsFlow_readout (K 0) J hJ hK hJK L H O
  have hder :
      (paraQGT (gibbsFlowParaKahler (K 0) J hJ L) (solder O) (solder H)).ep +
        (paraQGT (gibbsFlowParaKahler (K 0) J hJ L) (solder O)
          (solder (surprisalObservable (K 0) J hK hJK))).re =
      S₀.kksForm (generator J (O : Matrix n n ℝ)) (H : Matrix n n ℝ) +
        (paraQGT S₀.toParaKahlerDouble (solder O)
          (solder (surprisalObservable (K 0) J hK hJK))).re := by
    dsimp only [S₀]
    have hreS : (paraQGT (gibbsFlowParaKahler (K 0) J hJ L) (solder O)
          (solder (surprisalObservable (K 0) J hK hJK))).re =
        (paraQGT S₀.toParaKahlerDouble (solder O)
          (solder (surprisalObservable (K 0) J hK hJK))).re := by
      have h1 := (S₀.toParaKahlerDouble_solder_paraQGT O
        (surprisalObservable (K 0) J hK hJK)).1
      have h2 := gibbsFlow_metric_pullback (K 0) J hJ L hK O
        (surprisalObservable (K 0) J hK hJK)
      rw [paraQGT_re]
      exact h2.trans h1.symm
    rw [← hbridge.2.1, hreS]
  exact hcompat.2.congr_deriv hder

end GibbsBridge

/-! ## Section 2: `FiveGradedStateObj` & Functor `FiveGradedToSouriauParaQGT` -/

/-- A 5-graded superalgebra object equipped with a Souriau state functional `μ` and
a bilinear metric form `metricForm` symmetric on `sub`. -/
structure FiveGradedStateObj (R : Type uR) [CommRing R] extends FiveGradedObj.{uR, uA} R where
  μ : A →ₗ[R] R
  metricForm : LinearMap.BilinForm R A
  metric_symm : ∀ x ∈ sub, ∀ y ∈ sub, metricForm x y = metricForm y x

/-- Morphism of `FiveGradedStateObj R`: a `FiveGradedHom` that also pulls back `μ` and
`metricForm` on the 5-graded carrier submodule. -/
structure FiveGradedStateHom {R : Type uR} [CommRing R]
    (S₁ S₂ : FiveGradedStateObj.{uR, uA} R) where
  toFiveGradedHom : S₁.toFiveGradedObj ⟶ S₂.toFiveGradedObj
  pullback_mu : ∀ x ∈ S₁.sub, S₂.μ (toFiveGradedHom.toNonUnitalAlgHom x) = S₁.μ x
  pullback_metric : ∀ x ∈ S₁.sub, ∀ y ∈ S₁.sub,
    S₂.metricForm (toFiveGradedHom.toNonUnitalAlgHom x) (toFiveGradedHom.toNonUnitalAlgHom y) =
      S₁.metricForm x y

namespace FiveGradedStateHom

variable {R : Type uR} [CommRing R]

@[ext]
theorem ext {S₁ S₂ : FiveGradedStateObj.{uR, uA} R} {f g : FiveGradedStateHom S₁ S₂}
    (h : f.toFiveGradedHom = g.toFiveGradedHom) : f = g := by
  cases f
  cases g
  simp only at h
  subst h
  rfl

/-- Identity morphism in `FiveGradedStateObj R`. -/
def id (S : FiveGradedStateObj.{uR, uA} R) : FiveGradedStateHom S S where
  toFiveGradedHom := 𝟙 S.toFiveGradedObj
  pullback_mu := fun _ _ => rfl
  pullback_metric := fun _ _ _ _ => rfl

/-- Composition of morphisms in `FiveGradedStateObj R`. -/
def comp {S₁ S₂ S₃ : FiveGradedStateObj.{uR, uA} R}
    (f : FiveGradedStateHom S₁ S₂) (g : FiveGradedStateHom S₂ S₃) :
    FiveGradedStateHom S₁ S₃ where
  toFiveGradedHom := f.toFiveGradedHom ≫ g.toFiveGradedHom
  pullback_mu := fun x hx => by
    change S₃.μ (g.toFiveGradedHom.toNonUnitalAlgHom (f.toFiveGradedHom.toNonUnitalAlgHom x)) =
      S₁.μ x
    rw [g.pullback_mu _ (f.toFiveGradedHom.map_sub hx), f.pullback_mu x hx]
  pullback_metric := fun x hx y hy => by
    change S₃.metricForm
        (g.toFiveGradedHom.toNonUnitalAlgHom (f.toFiveGradedHom.toNonUnitalAlgHom x))
        (g.toFiveGradedHom.toNonUnitalAlgHom (f.toFiveGradedHom.toNonUnitalAlgHom y)) =
      S₁.metricForm x y
    rw [g.pullback_metric _ (f.toFiveGradedHom.map_sub hx) _ (f.toFiveGradedHom.map_sub hy),
      f.pullback_metric x hx y hy]

end FiveGradedStateHom

/-- Native Mathlib `CategoryTheory.Category` instance on `FiveGradedStateObj R`. -/
instance instCategoryFiveGradedStateObj (R : Type uR) [CommRing R] :
    CategoryTheory.Category.{uA, max uR (uA + 1)} (FiveGradedStateObj.{uR, uA} R) where
  Hom S₁ S₂ := FiveGradedStateHom S₁ S₂
  id S := FiveGradedStateHom.id S
  comp f g := FiveGradedStateHom.comp f g
  id_comp _ := by
    apply FiveGradedStateHom.ext
    exact Category.id_comp _
  comp_id _ := by
    apply FiveGradedStateHom.ext
    exact Category.comp_id _
  assoc _ _ _ := by
    apply FiveGradedStateHom.ext
    exact Category.assoc _ _ _

/-- Functor `FiveGradedStateObj R ⥤ SouriauParaQGTObj R` forgetting the 5-grading
projections and retaining the Lie/observable carrier `sub`, momentum covector `μ`,
and symmetric bilinear metric `metricForm`. -/
def FiveGradedToSouriauParaQGT (R : Type uR) [CommRing R] :
    FiveGradedStateObj.{uR, uA} R ⥤ SouriauParaQGTObj.{uR, uA} R where
  obj S :=
    { A := S.A
      ringInst := S.ringInst
      algInst := S.algInst
      g := S.sub
      μ := S.μ
      metricForm := S.metricForm
      metric_symm := S.metric_symm }
  map f :=
    { toNonUnitalAlgHom := f.toFiveGradedHom.toNonUnitalAlgHom
      map_g := f.toFiveGradedHom.map_sub
      pullback_mu := f.pullback_mu
      pullback_metric := f.pullback_metric }
  map_id _ := by
    apply SouriauParaQGTHom.ext
    rfl
  map_comp _ _ := by
    apply SouriauParaQGTHom.ext
    rfl

/-- Forgetful functor `FiveGradedStateObj R ⥤ FiveGradedObj R`. -/
def FiveGradedStateToFiveGraded (R : Type uR) [CommRing R] :
    FiveGradedStateObj.{uR, uA} R ⥤ FiveGradedObj.{uR, uA} R where
  obj S := S.toFiveGradedObj
  map f := f.toFiveGradedHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Any morphism in `FiveGradedStateObj ℝ` pulls back `kksForm` and `paraQGT` through
`FiveGradedToSouriauParaQGT ℝ`. -/
theorem FiveGradedStateHom.pullback_kks_and_paraQGT {S₁ S₂ : FiveGradedStateObj.{0, uA} ℝ}
    (f : FiveGradedStateHom S₁ S₂) {x y : S₁.A}
    (hx : x ∈ S₁.sub) (hy : y ∈ S₁.sub) (hcomm : x * y - y * x ∈ S₁.sub) :
    ((FiveGradedToSouriauParaQGT ℝ).obj S₂).kksForm
        (f.toFiveGradedHom.toNonUnitalAlgHom x)
        (f.toFiveGradedHom.toNonUnitalAlgHom y) =
      ((FiveGradedToSouriauParaQGT ℝ).obj S₁).kksForm x y ∧
    paraQGT ((FiveGradedToSouriauParaQGT ℝ).obj S₂).toParaKahlerDouble
        (solder ⟨f.toFiveGradedHom.toNonUnitalAlgHom x, f.toFiveGradedHom.map_sub hx⟩)
        (solder ⟨f.toFiveGradedHom.toNonUnitalAlgHom y, f.toFiveGradedHom.map_sub hy⟩) =
      paraQGT ((FiveGradedToSouriauParaQGT ℝ).obj S₁).toParaKahlerDouble
        (solder ⟨x, hx⟩) (solder ⟨y, hy⟩) :=
  ((FiveGradedToSouriauParaQGT ℝ).map f).pullback_kks_and_paraQGT hx hy hcomm

/-! ## Section 3: Covariant `CoreSplitCat` Transport of `noetherDual` & `superNoetherDual` -/

section CoreSplitTransport

variable {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)

private lemma liftU_mul_Gamma5 {n m : ℕ} (u : Matrix (Fin m) (Fin n) R) :
    Gamma5 pPlus m pMinus R * liftU pPlus pMinus u =
      liftU pPlus pMinus u * Gamma5 pPlus n pMinus R := by
  unfold Gamma5 SplitPeirceFrame.Gamma5
  rw [threeSectorFrame_P0, threeSectorFrame_P0]
  change (sectorPp pPlus m pMinus R - sectorP0 pPlus m pMinus R + sectorPm pPlus m pMinus R) *
      liftU pPlus pMinus u =
    liftU pPlus pMinus u *
      (sectorPp pPlus n pMinus R - sectorP0 pPlus n pMinus R + sectorPm pPlus n pMinus R)
  rw [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
    ← liftU_mul_sectorPp pPlus pMinus u,
    ← liftU_mul_sectorP0 pPlus pMinus u,
    ← liftU_mul_sectorPm pPlus pMinus u]

/-- Covariant `CoreSplitCat` transport of `noetherDual`: for any `f : CoreSplitHom n m`
(`f.v * f.u = 1`) and `U = liftU f.u`, `V = liftV f.v`,
`noetherDual (U * ρ * V) (U * X * V) = noetherDual ρ X`. No inverse of `U` is required. -/
theorem coreSplit_noetherDual_transport {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (ρ X : GLThreeSector pPlus n.dim pMinus R) :
    noetherDual (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v)
        (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) =
      noetherDual ρ X := by
  have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
    liftV_mul_liftU pPlus pMinus f.u f.v f.split
  change Matrix.trace ((liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
      (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v)) =
    Matrix.trace (ρ * X)
  have hmul : (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
      (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) =
      liftU pPlus pMinus f.u * (ρ * X * liftV pPlus pMinus f.v) := by
    calc
      (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
          (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v)
        = liftU pPlus pMinus f.u * ρ *
            (liftV pPlus pMinus f.v * liftU pPlus pMinus f.u) * X *
            liftV pPlus pMinus f.v := by simp only [Matrix.mul_assoc]
      _ = liftU pPlus pMinus f.u * (ρ * X * liftV pPlus pMinus f.v) := by
            rw [hVU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm]
  calc
    Matrix.trace ((ρ * X * liftV pPlus pMinus f.v) * liftU pPlus pMinus f.u)
      = Matrix.trace ((ρ * X) * (liftV pPlus pMinus f.v * liftU pPlus pMinus f.u)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (ρ * X) := by rw [hVU, Matrix.mul_one]

/-- Covariant `CoreSplitCat` transport of `superNoetherDual`: for any `f : CoreSplitHom n m`
(`f.v * f.u = 1`),
`superNoetherDual Γ₅_m (U * ρ * V) (U * X * V) = superNoetherDual Γ₅_n ρ X`. -/
theorem coreSplit_superNoetherDual_transport {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (ρ X : GLThreeSector pPlus n.dim pMinus R) :
    superNoetherDual (Gamma5 pPlus m.dim pMinus R)
        (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v)
        (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) =
      superNoetherDual (Gamma5 pPlus n.dim pMinus R) ρ X := by
  have hVU : liftV pPlus pMinus f.v * liftU pPlus pMinus f.u = 1 :=
    liftV_mul_liftU pPlus pMinus f.u f.v f.split
  have hUG : Gamma5 pPlus m.dim pMinus R * liftU pPlus pMinus f.u =
      liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R :=
    liftU_mul_Gamma5 pPlus pMinus f.u
  change Matrix.trace (Gamma5 pPlus m.dim pMinus R *
      (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
      (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v)) =
    Matrix.trace (Gamma5 pPlus n.dim pMinus R * ρ * X)
  have hmul : Gamma5 pPlus m.dim pMinus R *
      (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
      (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) =
      liftU pPlus pMinus f.u * (Gamma5 pPlus n.dim pMinus R * ρ * X * liftV pPlus pMinus f.v) := by
    calc
      Gamma5 pPlus m.dim pMinus R *
          (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) *
          (liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v)
        = (Gamma5 pPlus m.dim pMinus R * liftU pPlus pMinus f.u) * ρ *
            (liftV pPlus pMinus f.v * liftU pPlus pMinus f.u) * X *
            liftV pPlus pMinus f.v := by simp only [Matrix.mul_assoc]
      _ = (liftU pPlus pMinus f.u * Gamma5 pPlus n.dim pMinus R) * ρ *
            (1 : GLThreeSector pPlus n.dim pMinus R) * X *
            liftV pPlus pMinus f.v := by rw [hUG, hVU]
      _ = liftU pPlus pMinus f.u *
            (Gamma5 pPlus n.dim pMinus R * ρ * X * liftV pPlus pMinus f.v) := by
            rw [Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_comm]
  calc
    Matrix.trace ((Gamma5 pPlus n.dim pMinus R * ρ * X * liftV pPlus pMinus f.v) *
        liftU pPlus pMinus f.u)
      = Matrix.trace ((Gamma5 pPlus n.dim pMinus R * ρ * X) *
          (liftV pPlus pMinus f.v * liftU pPlus pMinus f.u)) := by
          simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Gamma5 pPlus n.dim pMinus R * ρ * X) := by rw [hVU, Matrix.mul_one]

/-- Linear map underlying `complementLiftAlgHom pPlus pMinus f`. -/
def complementLiftLinearMap {n m : CoreSplitCat R} (f : CoreSplitHom n m) :
    GLThreeSector pPlus n.dim pMinus R →ₗ[R] GLThreeSector pPlus m.dim pMinus R where
  toFun := complementLiftAlgHom pPlus pMinus f
  map_add' X Y := (complementLiftAlgHom pPlus pMinus f).map_add X Y
  map_smul' r X := (complementLiftAlgHom pPlus pMinus f).map_smul r X

/-- Dual-map pullback identity for `complementLiftAlgHom pPlus pMinus f` on `noetherDual`. -/
theorem coreSplit_complementLift_dualMap_noetherDual {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (ρ : GLThreeSector pPlus n.dim pMinus R) :
    LinearMap.dualMap (complementLiftLinearMap pPlus pMinus f)
        (noetherDual (complementLiftAlgHom pPlus pMinus f ρ)) =
      noetherDual ρ := by
  ext X
  exact coreSplit_noetherDual_transport pPlus pMinus f ρ X

/-- Dual-map pullback identity for `complementLiftAlgHom pPlus pMinus f` on `superNoetherDual`. -/
theorem coreSplit_complementLift_dualMap_superNoetherDual {n m : CoreSplitCat R}
    (f : CoreSplitHom n m) (ρ : GLThreeSector pPlus n.dim pMinus R) :
    LinearMap.dualMap (complementLiftLinearMap pPlus pMinus f)
        (superNoetherDual (Gamma5 pPlus m.dim pMinus R)
          (complementLiftAlgHom pPlus pMinus f ρ)) =
      superNoetherDual (Gamma5 pPlus n.dim pMinus R) ρ := by
  ext X
  exact coreSplit_superNoetherDual_transport pPlus pMinus f ρ X

private def traceKillingBilin (ι : Type*) [Fintype ι] (R₀ : Type uR) [CommRing R₀] :
    LinearMap.BilinForm R₀ (Matrix ι ι R₀) :=
  LinearMap.mk₂ R₀ (fun X Y => Matrix.trace (X * Y))
    (fun X₁ X₂ Y => by rw [add_mul, Matrix.trace_add])
    (fun r X Y => by rw [smul_mul_assoc, Matrix.trace_smul])
    (fun X Y₁ Y₂ => by rw [mul_add, Matrix.trace_add])
    (fun r X Y => by rw [mul_smul_comm, Matrix.trace_smul])

/-- Induced `FiveGradedStateObj R` on `glThreeSectorObj pPlus n.dim pMinus R isSuper`
with `μ = noetherDual ρ` and trace Killing metric `(X, Y) ↦ Tr(X * Y)`. -/
@[reducible]
def glThreeSectorTraceStateObj (n : CoreSplitCat R) (isSuper : Bool := true)
    (ρ : GLThreeSector pPlus n.dim pMinus R) :
    FiveGradedStateObj.{uR, uR} R where
  __ := glThreeSectorObj pPlus n.dim pMinus R isSuper
  μ := noetherDual ρ
  metricForm := traceKillingBilin (ThreeSectorIdx pPlus n.dim pMinus) R
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Covariant lift of a `CoreSplitHom f : n ⟶ m` to a `FiveGradedStateHom` between
`glThreeSectorTraceStateObj` objects, transporting `ρ ↦ U * ρ * V`. -/
def coreSplit_to_FiveGradedStateHom {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    (isSuper : Bool := true) (ρ : GLThreeSector pPlus n.dim pMinus R) :
    glThreeSectorTraceStateObj pPlus pMinus n isSuper ρ ⟶
      glThreeSectorTraceStateObj pPlus pMinus m isSuper
        (liftU pPlus pMinus f.u * ρ * liftV pPlus pMinus f.v) where
  toFiveGradedHom := complementLiftHom pPlus pMinus isSuper f
  pullback_mu := fun X _ => coreSplit_noetherDual_transport pPlus pMinus f ρ X
  pullback_metric := fun X _ Y _ => by
    change Matrix.trace ((liftU pPlus pMinus f.u * X * liftV pPlus pMinus f.v) *
        (liftU pPlus pMinus f.u * Y * liftV pPlus pMinus f.v)) = Matrix.trace (X * Y)
    exact coreSplit_noetherDual_transport pPlus pMinus f X Y

end CoreSplitTransport

/-! ## Section 4: `g₀` Cartan Gram Non-Degeneracy vs `g₊₂` Nilpotent Supertrace Split -/

section SupertraceSplitBridge

/-- `FiveGradedStateObj ℂ` on `sl(4|1)` (`sl41Obj`) with super-Noether covector
`superNoetherDual sl41Gamma5 ρ` and trace Killing metric `(X, Y) ↦ Tr(X * Y)`. -/
@[reducible]
def sl41StateObj (ρ : GLThreeSector 2 1 2 ℂ) : FiveGradedStateObj.{0, 0} ℂ where
  __ := sl41Obj
  μ := superNoetherDual sl41Gamma5 ρ
  metricForm := traceKillingBilin (ThreeSectorIdx 2 1 2) ℂ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- `FiveGradedStateObj ℝ` on `so(5,5)` (`so55Obj`) with Noether covector `noetherDual ρ`
and trace Killing metric `(X, Y) ↦ Tr(X * Y)`. -/
@[reducible]
def so55StateObj (ρ : GLThreeSector 4 2 4 ℝ) : FiveGradedStateObj.{0, 0} ℝ where
  __ := so55Obj
  μ := noetherDual ρ
  metricForm := traceKillingBilin (ThreeSectorIdx 4 2 4) ℝ
  metric_symm := fun X _ Y _ => Matrix.trace_mul_comm X Y

/-- Supertrace symmetry on `grade0Submodule`: even elements commute with `Γ₅`, so
`STr(X * Y) = STr(Y * X)` on `g₀`. -/
theorem supertrace_symm_on_grade0 {pPlus pZero pMinus : ℕ} {R₀ : Type*} [CommRing R₀]
    (X Y : GLThreeSector pPlus pZero pMinus R₀)
    (hX : X ∈ grade0Submodule pPlus pZero pMinus R₀) :
    supertraceThreeSector (X * Y) = supertraceThreeSector (Y * X) := by
  have hp : parityCond (threeSectorFrame pPlus pZero pMinus R₀) false X := by
    have h0 := parityCond_grade0 (threeSectorFrame pPlus pZero pMinus R₀) X
    change (threeSectorFrame pPlus pZero pMinus R₀).grade0 X = X at hX
    rw [hX] at h0
    exact h0
  unfold parityCond at hp
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  have hGsq : (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 *
      (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 = 1 :=
    (threeSectorFrame pPlus pZero pMinus R₀).Gamma5_sq
  have hcomm : (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X =
      X * (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 := by
    calc
      (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X
        = ((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X *
            (threeSectorFrame pPlus pZero pMinus R₀).Gamma5) *
            (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 := by
            rw [mul_assoc, hGsq, mul_one]
      _ = X * (threeSectorFrame pPlus pZero pMinus R₀).Gamma5 := by rw [hp]
  unfold supertraceThreeSector
  calc
    Matrix.trace ((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * (X * Y))
      = Matrix.trace (((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * X) * Y) := by
          rw [← Matrix.mul_assoc]
    _ = Matrix.trace ((X * (threeSectorFrame pPlus pZero pMinus R₀).Gamma5) * Y) := by
          rw [hcomm]
    _ = Matrix.trace (X * ((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * Y)) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.trace (((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * Y) * X) :=
          Matrix.trace_mul_comm X _
    _ = Matrix.trace ((threeSectorFrame pPlus pZero pMinus R₀).Gamma5 * (Y * X)) := by
          rw [Matrix.mul_assoc]

/-- **`g₀` Cartan Gram Non-Degeneracy vs `g₊₂` Nilpotent Supertrace Vanishing**:
1. On `sl(4|1)`, the `g₀` Cartan Gram matrix `sl41CartanGramMatrix` equals
   `diag(4, 4, -4)` with `det = -64 ≠ 0` (`sl41_cartan_supertrace_values`), and
   `STr(X * Y)` is symmetric on `g₀`.
2. On `g₊₂`, `gradeP2 X * gradeP2 Y = 0` so `STr(gradeP2 X * gradeP2 Y) = 0`
   (`gradeP2_supertrace_mul_eq_zero`) and `superNoetherDual Γ₅ (gradeP2 X) (gradeP2 Y) = 0`.
3. Across all four families (`sl(4|1)`, `osp(1|4)`, `osp(2|4)`, `so(5,5)`), `STr(P_a P_b) = 0`
   on `g₊₂` (`gp2_supertrace_vanishing_all_families`).
4. Connecting to `FiveGradedToSouriauParaQGT ℂ`: on `sl41StateObj ρ`, `μ` agrees with
   `supertraceThreeSector (ρ * -)` and vanishes on products of `g₊₂` elements. -/
theorem sl41_g0_cartan_vs_gp2_supertrace_split (ρ : GLThreeSector 2 1 2 ℂ) :
    (sl41CartanGramMatrix = Matrix.diagonal ![4, 4, -4] ∧
      Matrix.det sl41CartanGramMatrix = (-64 : ℂ) ∧
      Matrix.det sl41CartanGramMatrix ≠ 0) ∧
    (∀ X Y : GLThreeSector 2 1 2 ℂ,
      X ∈ grade0Submodule 2 1 2 ℂ →
      supertraceThreeSector (X * Y) = supertraceThreeSector (Y * X)) ∧
    (∀ {pPlus pZero pMinus : ℕ} (X Y : GLThreeSector pPlus pZero pMinus ℂ),
      supertraceThreeSector
        ((threeSectorFrame pPlus pZero pMinus ℂ).gradeP2 X *
         (threeSectorFrame pPlus pZero pMinus ℂ).gradeP2 Y) = 0) ∧
    ((∀ μ ν : Fin 4, supertraceThreeSector (sl41P μ * sl41P ν) = 0) ∧
      (∀ i j : Fin 3, supertraceThreeSector (osp14P i * osp14P j) = 0) ∧
      (∀ i j : Fin 3, supertraceThreeSector (osp24P i * osp24P j) = 0) ∧
      (∀ a b : Fin 6, supertraceThreeSector (so55P a * so55P b) = 0)) ∧
    (∀ X Y : GLThreeSector 2 1 2 ℂ,
      ((FiveGradedToSouriauParaQGT ℂ).obj (sl41StateObj ρ)).μ
        ((threeSectorFrame 2 1 2 ℂ).gradeP2 X * (threeSectorFrame 2 1 2 ℂ).gradeP2 Y) = 0) := by
  have hsl := sl41_cartan_supertrace_values
  refine ⟨⟨hsl.2.2.2.2.2.2.1, hsl.2.2.2.2.2.2.2.1, hsl.2.2.2.2.2.2.2.2⟩,
    fun X Y hX => supertrace_symm_on_grade0 X Y hX,
    fun {_ _ _} X Y => gradeP2_supertrace_mul_eq_zero X Y,
    gp2_supertrace_vanishing_all_families,
    fun X Y => ?_⟩
  change superNoetherCharge sl41Gamma5 ρ
      ((threeSectorFrame 2 1 2 ℂ).gradeP2 X * (threeSectorFrame 2 1 2 ℂ).gradeP2 Y) = 0
  rw [SplitPeirceFrame.gradeP2_mul_eq_zero, superNoetherCharge, Matrix.mul_zero, Matrix.trace_zero]

end SupertraceSplitBridge

/-! ## Section 5: Momentum Map `μ : G ⧸ H → g^*` as `CategoryTheory.NatTrans` on `SingleObj G ⥤ Type*` -/

section MomentumMapNatTrans

/-- Wrapper carrier for matrices under conjugation `g • ρ = g * ρ * g⁻¹`, avoiding
diamond conflicts with Mathlib's left-multiplication `DistribMulAction (GL n R) (Matrix n m R)`. -/
@[ext]
structure MatrixConjCarrier (n : Type uN) (R : Type uR) where
  mat : Matrix n n R

instance {n : Type uN} {R : Type uR} [Zero R] : Inhabited (MatrixConjCarrier n R) where
  default := ⟨0⟩

/-- Concrete `MatrixConjCarrier` witness on `2 × 2` real matrices. -/
def witnessMatrixConjCarrier : MatrixConjCarrier (Fin 2) ℝ := ⟨1⟩

instance {n : Type uN} {R : Type uR} [Fintype n] [DecidableEq n] [CommRing R] :
    MulAction (Matrix.GeneralLinearGroup n R) (MatrixConjCarrier n R) where
  smul g ρ :=
    ⟨(g : Matrix n n R) * ρ.mat * ((g⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)⟩
  one_smul ρ := by
    apply MatrixConjCarrier.ext
    change (1 : Matrix n n R) * ρ.mat * (1 : Matrix n n R) = ρ.mat
    simp
  mul_smul g h ρ := by
    apply MatrixConjCarrier.ext
    change (((g * h : Matrix.GeneralLinearGroup n R) : Matrix n n R) * ρ.mat *
        (((g * h)⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) =
      ((g : Matrix n n R) *
        ((h : Matrix n n R) * ρ.mat * ((h⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)) *
        ((g⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R))
    simp [mul_inv_rev, Matrix.mul_assoc]

@[simp]
lemma matrixConjCarrier_smul_mat {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R))
    (g : G) (ρ : MatrixConjCarrier n R) :
    (g • ρ).mat =
      ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) * ρ.mat *
        (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) := rfl

lemma mem_stabilizer_matrixConjCarrier_iff {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R))
    (ρ₀ : MatrixConjCarrier n R) (g : G) :
    g ∈ MulAction.stabilizer G ρ₀ ↔
      ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) * ρ₀.mat *
        (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) = ρ₀.mat := by
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact congrArg MatrixConjCarrier.mat h
  · intro h
    exact MatrixConjCarrier.ext h

private def homToG (G : Type uG) [Group G] {X Y : SingleObj G} (f : X ⟶ Y) : G := f

private lemma homToG_id (G : Type uG) [Group G] (X : SingleObj G) :
    homToG G (𝟙 X) = 1 := rfl

private lemma homToG_comp (G : Type uG) [Group G] {X Y Z : SingleObj G}
    (f : X ⟶ Y) (g : Y ⟶ Z) :
    homToG G (f ≫ g) = homToG G g * homToG G f := rfl

/-- Left-coset orbit functor `SingleObj G ⥤ Type*` sending the unique object to `G ⧸ H`
with `H := MulAction.stabilizer G ρ₀` and each `g : G` to left translation `x ↦ g • x`. -/
def orbitFunctor {n : Type uN} {R : Type uR} [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) (ρ₀ : MatrixConjCarrier n R) :
    SingleObj G ⥤ Type (max uN uR) where
  obj _ := G ⧸ MulAction.stabilizer G ρ₀
  map f := TypeCat.ofHom (fun x => homToG G f • x)
  map_id X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    change homToG G (𝟙 X) • x = x
    rw [homToG_id]
    exact one_smul G x
  map_comp f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    change homToG G (f ≫ g) • x = homToG G g • (homToG G f • x)
    rw [homToG_comp]
    exact mul_smul (homToG G g) (homToG G f) x

/-- Coadjoint dual action `Ad^*(g) μ` defined by `(Ad^*(g) μ)(X) = μ(g⁻¹ * X * g)`. -/
def coadjointDualMap {n : Type uN} {R : Type uR} [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) (g : G)
    (μ : Module.Dual R (Matrix n n R)) : Module.Dual R (Matrix n n R) where
  toFun X :=
    μ ((((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
        Matrix n n R) * X *
      ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R))
  map_add' X Y := by
    rw [Matrix.mul_add, Matrix.add_mul, μ.map_add]
  map_smul' r X := by
    rw [Matrix.mul_smul, Matrix.smul_mul, μ.map_smul, RingHom.id_apply]

/-- Coadjoint representation functor `SingleObj G ⥤ Type*` sending the unique object to
`Module.Dual R (Matrix n n R)` and each `g : G` to `Ad^*(g)`. -/
def coadjointDualFunctor (n : Type uN) (R : Type uR)
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) :
    SingleObj G ⥤ Type (max uN uR) where
  obj _ := Module.Dual R (Matrix n n R)
  map f := TypeCat.ofHom (coadjointDualMap G (homToG G f))
  map_id X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext μ
    apply LinearMap.ext
    intro A
    change coadjointDualMap G (homToG G (𝟙 X)) μ A = μ A
    rw [homToG_id]
    simp [coadjointDualMap]
  map_comp f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext μ
    apply LinearMap.ext
    intro A
    change coadjointDualMap G (homToG G (f ≫ g)) μ A =
      coadjointDualMap G (homToG G g) (coadjointDualMap G (homToG G f) μ) A
    rw [homToG_comp]
    dsimp only [coadjointDualMap, LinearMap.coe_mk, AddHom.coe_mk]
    apply congrArg μ
    simp [mul_inv_rev, Matrix.mul_assoc]

/-- **`G`-Equivariance of the Momentum Map `μ : G ⧸ H → g^*` as a Genuine
`CategoryTheory.NatTrans` on `SingleObj G ⥤ Type*`**:
`momentumMapNatTrans G ρ₀ : orbitFunctor G ρ₀ ⟶ coadjointDualFunctor n R G` maps
`x ∈ G ⧸ H` to `noetherDual (ofQuotientStabilizer G ρ₀ x).mat`, and its naturality
square establishes `μ(g • x) = Ad^*(g)(μ(x))`. -/
def momentumMapNatTrans {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) (ρ₀ : MatrixConjCarrier n R) :
    orbitFunctor G ρ₀ ⟶ coadjointDualFunctor n R G where
  app _ := TypeCat.ofHom (fun x => noetherDual (MulAction.ofQuotientStabilizer G ρ₀ x).mat)
  naturality _ _ g := by
    dsimp [orbitFunctor, coadjointDualFunctor]
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply LinearMap.ext
    intro X
    change noetherDual (MulAction.ofQuotientStabilizer G ρ₀ (homToG G g • x)).mat X =
      coadjointDualMap G (homToG G g) (noetherDual (MulAction.ofQuotientStabilizer G ρ₀ x).mat) X
    rw [MulAction.ofQuotientStabilizer_smul]
    simp only [noetherDual_apply, noetherCharge, coadjointDualMap, LinearMap.coe_mk,
      AddHom.coe_mk, matrixConjCarrier_smul_mat]
    set gm : Matrix n n R := ((homToG G g : Matrix.GeneralLinearGroup n R) : Matrix n n R)
    set ginv : Matrix n n R :=
      (((homToG G g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
        Matrix n n R)
    set ρ : Matrix n n R := (MulAction.ofQuotientStabilizer G ρ₀ x).mat
    calc
      Matrix.trace (gm * ρ * ginv * X)
        = Matrix.trace (gm * (ρ * ginv * X)) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ * ginv * X) * gm) := Matrix.trace_mul_comm gm _
      _ = Matrix.trace (ρ * (ginv * X * gm)) := by simp only [Matrix.mul_assoc]

/-- Coadjoint dual action `Ad^*(g)` restricted to an `Ad(G)`-invariant submodule `gSub`. -/
def coadjointSubDualMap {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R))
    (gSub : Submodule R (Matrix n n R))
    (hInv : ∀ (g : G) {X : Matrix n n R}, X ∈ gSub →
      (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) * X * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) ∈ gSub)
    (g : G) (μ : Module.Dual R gSub) : Module.Dual R gSub where
  toFun X :=
    μ ⟨(((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
        Matrix n n R) * X.1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R),
      hInv g X.2⟩
  map_add' X Y := by
    have h : (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
        Matrix n n R) * (X.1 + Y.1) *
        ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
        ((((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
            Matrix n n R) * X.1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R)) +
        ((((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
            Matrix n n R) * Y.1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
      rw [Matrix.mul_add, Matrix.add_mul]
    have heq : (⟨(((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) * (X + Y).1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R),
        hInv g (X + Y).2⟩ : gSub) =
        ⟨_, hInv g X.2⟩ + ⟨_, hInv g Y.2⟩ := Subtype.ext h
    rw [heq, μ.map_add]
  map_smul' r X := by
    have h : (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
        Matrix n n R) * (r • X).1 *
        ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) =
        r • ((((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
            Matrix n n R) * X.1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R)) := by
      change _ * (r • X.1) * _ = _
      rw [Matrix.mul_smul, Matrix.smul_mul]
    have heq : (⟨(((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) * (r • X).1 * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R),
        hInv g (r • X).2⟩ : gSub) =
        r • ⟨_, hInv g X.2⟩ := Subtype.ext h
    rw [heq, μ.map_smul, RingHom.id_apply]

/-- `Ad(G)`-invariant Lie submodule coadjoint dual functor `SingleObj G ⥤ Type*` with
codomain literally `Module.Dual R gSub` (`g^*`). -/
def coadjointSubDualFunctor {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R))
    (gSub : Submodule R (Matrix n n R))
    (hInv : ∀ (g : G) {X : Matrix n n R}, X ∈ gSub →
      (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) * X * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) ∈ gSub) :
    SingleObj G ⥤ Type (max uN uR) where
  obj _ := Module.Dual R gSub
  map f := TypeCat.ofHom (coadjointSubDualMap G gSub hInv (homToG G f))
  map_id X := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext μ
    apply LinearMap.ext
    intro A
    change coadjointSubDualMap G gSub hInv (homToG G (𝟙 X)) μ A = μ A
    rw [homToG_id]
    simp [coadjointSubDualMap]
  map_comp f g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext μ
    apply LinearMap.ext
    intro A
    change coadjointSubDualMap G gSub hInv (homToG G (f ≫ g)) μ A =
      coadjointSubDualMap G gSub hInv (homToG G g)
        (coadjointSubDualMap G gSub hInv (homToG G f) μ) A
    rw [homToG_comp]
    dsimp only [coadjointSubDualMap, LinearMap.coe_mk, AddHom.coe_mk]
    apply congrArg μ
    apply Subtype.ext
    simp [mul_inv_rev, Matrix.mul_assoc]

/-- Momentum map `μ : G ⧸ H → g^*` restricted to an `Ad(G)`-invariant submodule `gSub`
as a `CategoryTheory.NatTrans` on `SingleObj G ⥤ Type*`. -/
def momentumMapSubNatTrans {n : Type uN} {R : Type uR}
    [Fintype n] [DecidableEq n] [CommRing R]
    (G : Subgroup (Matrix.GeneralLinearGroup n R)) (ρ₀ : MatrixConjCarrier n R)
    (gSub : Submodule R (Matrix n n R))
    (hInv : ∀ (g : G) {X : Matrix n n R}, X ∈ gSub →
      (((g : Matrix.GeneralLinearGroup n R)⁻¹ : Matrix.GeneralLinearGroup n R) :
          Matrix n n R) * X * ((g : Matrix.GeneralLinearGroup n R) : Matrix n n R) ∈ gSub) :
    orbitFunctor G ρ₀ ⟶ coadjointSubDualFunctor G gSub hInv where
  app _ := TypeCat.ofHom
    (fun x => (noetherDual (MulAction.ofQuotientStabilizer G ρ₀ x).mat).domRestrict gSub)
  naturality _ _ g := by
    apply TypeCat.Hom.ext
    apply TypeCat.Fun.ext
    funext x
    apply LinearMap.ext
    intro X
    have hnat := LinearMap.congr_fun
      (congrArg (fun φ : (orbitFunctor G ρ₀).obj (SingleObj.star G) ⟶
          (coadjointDualFunctor n R G).obj (SingleObj.star G) =>
        (φ x : Module.Dual R (Matrix n n R)))
        ((momentumMapNatTrans G ρ₀).naturality g))
      X.1
    exact hnat

/-! ### Cross-Morphism Pullback Naturality `φ^*(μ₂ (φ_orbit x)) = μ₁ x` -/

section CrossMorphismNaturality

/-- Induced equivariant map on stabilizer quotients `G₁ ⧸ H₁ → G₂ ⧸ H₂` from a group
homomorphism `ψ : G₁ →* G₂` mapping `H₁ ≤ ψ⁻¹(H₂)`. -/
def quotientOrbitMap {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (ψ : G₁ →* G₂) (hH : ∀ g ∈ H₁, ψ g ∈ H₂) :
    G₁ ⧸ H₁ → G₂ ⧸ H₂ :=
  Quotient.map' ψ fun a b hab => by
    rw [QuotientGroup.leftRel_apply] at hab ⊢
    have hinv : (ψ a)⁻¹ * ψ b = ψ (a⁻¹ * b) := by
      rw [ψ.map_mul, ψ.map_inv]
    rw [hinv]
    exact hH _ hab

@[simp]
lemma quotientOrbitMap_mk {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (ψ : G₁ →* G₂) (hH : ∀ g ∈ H₁, ψ g ∈ H₂) (g : G₁) :
    quotientOrbitMap ψ hH (QuotientGroup.mk g) = QuotientGroup.mk (ψ g) := rfl

lemma quotientOrbitMap_smul {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂}
    (ψ : G₁ →* G₂) (hH : ∀ g ∈ H₁, ψ g ∈ H₂) (g : G₁) (x : G₁ ⧸ H₁) :
    quotientOrbitMap ψ hH (g • x) = (ψ g) • quotientOrbitMap ψ hH x := by
  induction x using Quotient.inductionOn' with
  | h k =>
    change QuotientGroup.mk (ψ (g * k)) = QuotientGroup.mk (ψ g * ψ k)
    rw [ψ.map_mul]

/-- **Cross-Morphism Pullback Naturality for Unital Trace-Preserving Equivariant Maps**:
Given a unital trace-preserving algebra homomorphism `φ : Matrix n₁ n₁ R →ₐ[R] Matrix n₂ n₂ R`,
a group homomorphism `ψ : G₁ →* G₂` intertwining conjugation (`φ(g • M) = ψ(g) • φ(M)`),
and compatible basepoints `φ ρ₁.mat = ρ₂.mat`, we get the induced orbit map
`φ_orbit : G₁ ⧸ H₁ → G₂ ⧸ H₂` and exact contravariant pullback naturality
`φ^*(μ₂ (φ_orbit x)) = μ₁ x`. -/
theorem orbitEquiv_pullback_naturality
    {n₁ n₂ : Type*} {R : Type uR}
    [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂] [CommRing R]
    {G₁ : Subgroup (Matrix.GeneralLinearGroup n₁ R)}
    {G₂ : Subgroup (Matrix.GeneralLinearGroup n₂ R)}
    (ρ₁ : MatrixConjCarrier n₁ R) (ρ₂ : MatrixConjCarrier n₂ R)
    (φ : Matrix n₁ n₁ R →ₐ[R] Matrix n₂ n₂ R)
    (hTrace : ∀ M : Matrix n₁ n₁ R, Matrix.trace (φ M) = Matrix.trace M)
    (ψ : G₁ →* G₂)
    (hEquiv : ∀ (g : G₁) (M : MatrixConjCarrier n₁ R),
      φ (g • M).mat = (ψ g • ⟨φ M.mat⟩ : MatrixConjCarrier n₂ R).mat)
    (hBase : φ ρ₁.mat = ρ₂.mat) :
    ∃ φ_orbit : G₁ ⧸ MulAction.stabilizer G₁ ρ₁ → G₂ ⧸ MulAction.stabilizer G₂ ρ₂,
      (∀ g : G₁, ∀ x, φ_orbit (g • x) = ψ g • φ_orbit x) ∧
      (∀ x : G₁ ⧸ MulAction.stabilizer G₁ ρ₁,
        (MulAction.ofQuotientStabilizer G₂ ρ₂ (φ_orbit x)).mat =
          φ (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat) ∧
      (∀ x : G₁ ⧸ MulAction.stabilizer G₁ ρ₁,
        LinearMap.dualMap φ.toLinearMap
            (noetherDual (MulAction.ofQuotientStabilizer G₂ ρ₂ (φ_orbit x)).mat) =
          noetherDual (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat) := by
  have hH : ∀ g ∈ MulAction.stabilizer G₁ ρ₁, ψ g ∈ MulAction.stabilizer G₂ ρ₂ := by
    intro g hg
    rw [mem_stabilizer_matrixConjCarrier_iff]
    rw [MulAction.mem_stabilizer_iff] at hg
    have h1 := hEquiv g ρ₁
    rw [hg, hBase] at h1
    exact h1.symm
  let φ_orbit := quotientOrbitMap ψ hH
  refine ⟨φ_orbit, fun g x => quotientOrbitMap_smul ψ hH g x, ?_, ?_⟩
  · intro x
    induction x using Quotient.inductionOn' with
    | h k =>
      change (MulAction.ofQuotientStabilizer G₂ ρ₂ (QuotientGroup.mk (ψ k))).mat =
        φ (MulAction.ofQuotientStabilizer G₁ ρ₁ (QuotientGroup.mk k)).mat
      change (ψ k • ρ₂).mat = φ (k • ρ₁).mat
      rw [hEquiv k ρ₁, hBase]
  · intro x
    ext X
    induction x using Quotient.inductionOn' with
    | h k =>
      change noetherDual (MulAction.ofQuotientStabilizer G₂ ρ₂ (QuotientGroup.mk (ψ k))).mat
          (φ X) =
        noetherDual (MulAction.ofQuotientStabilizer G₁ ρ₁ (QuotientGroup.mk k)).mat X
      change Matrix.trace ((ψ k • ρ₂).mat * φ X) = Matrix.trace ((k • ρ₁).mat * X)
      have hρeq : (⟨φ ρ₁.mat⟩ : MatrixConjCarrier n₂ R) = ρ₂ := MatrixConjCarrier.ext hBase
      have hstep : (ψ k • ρ₂).mat = φ (k • ρ₁).mat := by
        rw [← hρeq, ← hEquiv k ρ₁]
      rw [hstep, ← map_mul, hTrace]

/-- **Cross-Morphism Pullback Naturality for `CoreSplitHom` Embeddings**:
Given `f : CoreSplitHom n m` (`U = liftU f.u`, `V = liftV f.v`, `V * U = 1`),
`φ := complementLiftAlgHom pPlus pMinus f`, a group hom `ψ : G₁ →* G₂` intertwining
conjugation with `φ` (`U * (g • M).mat * V = (ψ g • ⟨U * M.mat * V⟩).mat`), and
basepoint `ρ₂.mat = U * ρ₁.mat * V`, we obtain `φ_orbit : G₁ ⧸ H₁ → G₂ ⧸ H₂` with
exact contravariant pullback naturality `φ^*(μ₂ (φ_orbit x)) = μ₁ x`. -/
theorem coreSplit_orbit_pullback_naturality
    {R : Type uR} [CommRing R] (pPlus pMinus : ℕ)
    {n m : CoreSplitCat R} (f : CoreSplitHom n m)
    {G₁ : Subgroup (Matrix.GeneralLinearGroup (ThreeSectorIdx pPlus n.dim pMinus) R)}
    {G₂ : Subgroup (Matrix.GeneralLinearGroup (ThreeSectorIdx pPlus m.dim pMinus) R)}
    (ρ₁ : MatrixConjCarrier (ThreeSectorIdx pPlus n.dim pMinus) R)
    (ρ₂ : MatrixConjCarrier (ThreeSectorIdx pPlus m.dim pMinus) R)
    (ψ : G₁ →* G₂)
    (hEquiv : ∀ (g : G₁) (M : MatrixConjCarrier (ThreeSectorIdx pPlus n.dim pMinus) R),
      complementLiftAlgHom pPlus pMinus f (g • M).mat =
        (ψ g • ⟨complementLiftAlgHom pPlus pMinus f M.mat⟩ :
          MatrixConjCarrier (ThreeSectorIdx pPlus m.dim pMinus) R).mat)
    (hBase : complementLiftAlgHom pPlus pMinus f ρ₁.mat = ρ₂.mat) :
    ∃ φ_orbit : G₁ ⧸ MulAction.stabilizer G₁ ρ₁ → G₂ ⧸ MulAction.stabilizer G₂ ρ₂,
      (∀ g : G₁, ∀ x, φ_orbit (g • x) = ψ g • φ_orbit x) ∧
      (∀ x : G₁ ⧸ MulAction.stabilizer G₁ ρ₁,
        (MulAction.ofQuotientStabilizer G₂ ρ₂ (φ_orbit x)).mat =
          complementLiftAlgHom pPlus pMinus f
            (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat) ∧
      (∀ x : G₁ ⧸ MulAction.stabilizer G₁ ρ₁,
        LinearMap.dualMap (complementLiftLinearMap pPlus pMinus f)
            (noetherDual (MulAction.ofQuotientStabilizer G₂ ρ₂ (φ_orbit x)).mat) =
          noetherDual (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat) := by
  have hH : ∀ g ∈ MulAction.stabilizer G₁ ρ₁, ψ g ∈ MulAction.stabilizer G₂ ρ₂ := by
    intro g hg
    rw [mem_stabilizer_matrixConjCarrier_iff]
    rw [MulAction.mem_stabilizer_iff] at hg
    have h1 := hEquiv g ρ₁
    rw [hg, hBase] at h1
    exact h1.symm
  let φ_orbit := quotientOrbitMap ψ hH
  have horb : ∀ x : G₁ ⧸ MulAction.stabilizer G₁ ρ₁,
      (MulAction.ofQuotientStabilizer G₂ ρ₂ (φ_orbit x)).mat =
        complementLiftAlgHom pPlus pMinus f
          (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat := by
    intro x
    induction x using Quotient.inductionOn' with
    | h k =>
      change (ψ k • ρ₂).mat = complementLiftAlgHom pPlus pMinus f (k • ρ₁).mat
      have hρeq : (⟨complementLiftAlgHom pPlus pMinus f ρ₁.mat⟩ :
          MatrixConjCarrier (ThreeSectorIdx pPlus m.dim pMinus) R) = ρ₂ :=
        MatrixConjCarrier.ext hBase
      rw [← hρeq, ← hEquiv k ρ₁]
  refine ⟨φ_orbit, fun g x => quotientOrbitMap_smul ψ hH g x, horb, ?_⟩
  intro x
  rw [horb x]
  exact coreSplit_complementLift_dualMap_noetherDual pPlus pMinus f
    (MulAction.ofQuotientStabilizer G₁ ρ₁ x).mat

end CrossMorphismNaturality

end MomentumMapNatTrans

/-! ## Section 6: Modular Surprisal `S_mod = K(β) - Ψ(β)·1` & KKS / `RealMatrixGibbs` Bridge -/

section ModularSurprisalBridge

/-- Modular surprisal `S_mod = K - ψ · 1` lies in `Subalgebra.centralizer R {K}` and
annihilates the derived `kksForm` of any `SouriauParaQGTObj` whose momentum covector
pulls back `noetherDual ρ` along `φ : S.A ≃ₐ[R] Matrix ι ι R` with `Commute ρ K`. -/
theorem modularSurprisal_centralizer_and_kks_zero
    {ι : Type uN} [Fintype ι] [DecidableEq ι] {R : Type uR} [CommRing R]
    (S : SouriauParaQGTObj.{uR, uA} R)
    (φ : S.A ≃ₐ[R] Matrix ι ι R)
    (ρ K H : Matrix ι ι R) (ψ : R)
    (hμ : ∀ x : S.A, S.μ x = noetherDual ρ (φ x))
    (hρK : Commute ρ K) :
    modularSurprisal K ψ ∈ Subalgebra.centralizer R ({K} : Set (Matrix ι ι R)) ∧
    S.kksForm (φ.symm (modularSurprisal K ψ)) (φ.symm H) = 0 := by
  refine ⟨(modularSurprisal_mem_commutant K ψ).2, ?_⟩
  unfold SouriauParaQGTObj.kksForm
  rw [hμ, map_sub, map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply]
  exact kks_modularSurprisal_eq_zero_of_commute ρ K H ψ hρK

/-- Modular surprisal compatibility on `SouriauParaQGTObj.ofGibbs` and `RealMatrixGibbs`:
1. `modularSurprisal K (massieu K) ∈ Subalgebra.centralizer ℝ {K}`;
2. `(surprisalObservable K J hK hJK : Matrix n n ℝ) = -modularSurprisal K (massieu K)`;
3. `gibbsSouriauForm K J hJ (surprisalObservable K J hK hJK) A =
      matrixKKS (noetherDual (density K)) (-modularSurprisal K (massieu K)) (generator J A) = 0`;
4. `(SouriauParaQGTObj.ofGibbs K J hJ hK L).kksForm (modularSurprisal K ψ) H = 0` for all `H, ψ`;
5. The split Para-Berry part `.ep` of `paraQGT (gibbsFlowParaKahler K J hJ L)` vanishes on
   `surprisalObservable`, while `.re` equals `gibbsOnsagerForm`. -/
theorem realMatrixGibbs_modularSurprisal_paraQGT_compat
    {n α : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype α]
    (K J : Matrix n n ℝ) (hJ : star J = -J) (hK : IsSelfAdjoint K)
    (hJK : Commute J K) (L : α → Matrix n n ℝ)
    (A : observables J) (H : Matrix n n ℝ) (ψ : ℝ) :
    modularSurprisal K (RealMatrixGibbs.massieu K) ∈
      Subalgebra.centralizer ℝ ({K} : Set (Matrix n n ℝ)) ∧
    (surprisalObservable K J hK hJK : Matrix n n ℝ) =
      -modularSurprisal K (RealMatrixGibbs.massieu K) ∧
    (RealMatrixGibbs.gibbsSouriauForm K J hJ
        (surprisalObservable K J hK hJK) A =
      matrixKKS (noetherDual (RealMatrixGibbs.density K))
        (-modularSurprisal K (RealMatrixGibbs.massieu K))
        (generator J (A : Matrix n n ℝ)) ∧
      matrixKKS (noetherDual (RealMatrixGibbs.density K))
        (-modularSurprisal K (RealMatrixGibbs.massieu K))
        (generator J (A : Matrix n n ℝ)) = 0) ∧
    (SouriauParaQGTObj.ofGibbs K J hJ hK L).kksForm (modularSurprisal K ψ) H = 0 ∧
    (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A)
      (solder (surprisalObservable K J hK hJK))).ep = 0 ∧
    (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A)
      (solder (surprisalObservable K J hK hJK))).re =
      gibbsOnsagerForm K J L A (surprisalObservable K J hK hJK) := by
  have hcent := (modularSurprisal_mem_commutant K (RealMatrixGibbs.massieu K)).2
  have hsurp : (surprisalObservable K J hK hJK : Matrix n n ℝ) =
      -modularSurprisal K (RealMatrixGibbs.massieu K) := by
    rw [surprisalObservable_val]
    exact realMatrixGibbs_surprisal_eq_neg_modularSurprisal K hK
  have hbridge := realMatrixGibbs_gibbsSouriauForm_eq_matrixKKS_modularSurprisal K J hJ hK hJK A
  have hkks_ofGibbs :
      (SouriauParaQGTObj.ofGibbs K J hJ hK L).kksForm (modularSurprisal K ψ) H = 0 :=
    realMatrixGibbs_kks_modularSurprisal_eq_zero K H ψ
  have hQ := solder_paraQGT (gibbsOnsagerBilin K J L)
    (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A
    (surprisalObservable K J hK hJK)
  have hsour : gibbsSouriauForm K J hJ (surprisalObservable K J hK hJK) A = 0 :=
    gibbsSouriauForm_surprisal K J hJ hK hJK A
  have hep : (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A)
      (solder (surprisalObservable K J hK hJK))).ep = 0 := by
    unfold gibbsFlowParaKahler
    rw [hQ.2, gibbsSouriauBilin_apply, gibbsSouriauForm_skew, hsour, neg_zero]
  have hre : (paraQGT (gibbsFlowParaKahler K J hJ L) (solder A)
      (solder (surprisalObservable K J hK hJK))).re =
      gibbsOnsagerForm K J L A (surprisalObservable K J hK hJK) := by
    unfold gibbsFlowParaKahler
    rw [hQ.1, gibbsOnsagerBilin_apply]
  exact ⟨hcent, hsurp, hbridge, hkks_ofGibbs, hep, hre⟩

end ModularSurprisalBridge

/-! ## Section 7: Concrete Witnesses & Axiom Audit -/

/-- Constructive `FiveGradedStateObj ℝ` witness on `so(5,5)` (`(4|2|4)`). -/
def witnessFiveGradedStateObj : FiveGradedStateObj ℝ :=
  so55StateObj 1

/-- Constructive `FiveGradedStateHom` identity witness on `so(5,5)`. -/
def witnessFiveGradedStateHom :
    FiveGradedStateHom witnessFiveGradedStateObj witnessFiveGradedStateObj :=
  FiveGradedStateHom.id witnessFiveGradedStateObj

/-- Constructive `SouriauParaQGTObj ℝ` witness obtained via `FiveGradedToSouriauParaQGT ℝ`. -/
def witnessSouriauParaQGTObj : SouriauParaQGTObj ℝ :=
  (FiveGradedToSouriauParaQGT ℝ).obj witnessFiveGradedStateObj

/-- Constructive `SouriauParaQGTHom` witness obtained via `FiveGradedToSouriauParaQGT ℝ`. -/
def witnessSouriauParaQGTHom :
    SouriauParaQGTHom witnessSouriauParaQGTObj witnessSouriauParaQGTObj :=
  (FiveGradedToSouriauParaQGT ℝ).map witnessFiveGradedStateHom

instance : Inhabited (FiveGradedStateObj ℝ) where
  default := witnessFiveGradedStateObj

instance : Inhabited (FiveGradedStateHom witnessFiveGradedStateObj witnessFiveGradedStateObj) where
  default := witnessFiveGradedStateHom

instance : Inhabited (SouriauParaQGTObj ℝ) where
  default := witnessSouriauParaQGTObj

instance : Inhabited (SouriauParaQGTHom witnessSouriauParaQGTObj witnessSouriauParaQGTObj) where
  default := witnessSouriauParaQGTHom

/-- Explicit non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ` (Trap T16). -/
theorem matrix_fin2_real_noncommutative :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_noncommutative ℝ

/-- Explicit non-commutativity witness on `GLThreeSector 1 1 1 ℝ` (Trap T16). -/
theorem glThreeSector_real_noncommutative :
    ∃ A B : GLThreeSector 1 1 1 ℝ, A * B ≠ B * A :=
  glThreeSector_noncommutative ℝ

#print axioms SouriauParaQGTHom.pullback_kks_and_paraQGT
#print axioms SouriauParaQGTObj.ofGibbs
#print axioms ofGibbs_bridge_gibbsFlow_readout
#print axioms ofGibbs_bridge_massieu_and_flow_compatibility
#print axioms FiveGradedToSouriauParaQGT
#print axioms coreSplit_noetherDual_transport
#print axioms coreSplit_superNoetherDual_transport
#print axioms sl41_g0_cartan_vs_gp2_supertrace_split
#print axioms momentumMapNatTrans
#print axioms momentumMapSubNatTrans
#print axioms orbitEquiv_pullback_naturality
#print axioms coreSplit_orbit_pullback_naturality
#print axioms modularSurprisal_centralizer_and_kks_zero
#print axioms realMatrixGibbs_modularSurprisal_paraQGT_compat

end InfoGeometry.Synthesis.FiveGradedSouriauParaQGTFunctor
