/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
import InfoGeometry.OperatorAlgebra.CartanWeylGroupoid
import InfoGeometry.OperatorAlgebra.GerbeTwistedCurvatureTorsion
import InfoGeometry.Categorical.ProjectionLatticeAndDye

/-!
# Groupoid `H²(G, 𝕋)` Cohomology, Čech `H³` Bundle Gerbes & Borel/Dye Boundaries (`A2`)

1. **`H²(R, 𝕋)` (`[discrete / countable Borel measured]`):** `NormalizedGroupoidOneCochain`,
   `coboundaryTwoCocycle`, `GroupoidH2Class` (M3→M5 interface), Morita triviality under a
   measurable basepoint (`kleinFourTwoCocycle` pointwise `≠ 1` yet `= 1` in `GroupoidH2Class`),
   and gauge invariance on `CentralCircleTwist (PairRelObj R)`.
2. **Mathlib `LowDegree` bridge (`[algebraic]`):** `NormalizedGroupTwoCocycle`, `GroupH2Class`,
   monomorphism into `groupCohomology.H2 (Rep.trivial ℤ G (Additive Circle))`, and nontriviality
   of `kleinFourBicharacter` in Mathlib `H2`.
3. **Čech `U(1)` bundle-gerbe 3-cocycle & Dixmier–Douady shift (`[algebraic]`):**
   `CechBundleGerbe3Cocycle` (M3→M5 interface) from central `gerbeDefect`, integer 3-cocycle
   lift via `Real.fourierChar`/`Circle.exp_eq_one`, 5-fold law, sheet shift, and `∂Δ⁴` witness.
4. **Explicit `BUCKET 3` boundaries & Type `I₂` separation:** `BorelMeasurableSelectionBoundary`,
   `FeldmanMooreConverseBoundary` (noting Mathlib `Measure.condKernel`), `InfiniteDimDyeBoundary`,
   and `typeI2_cartan_vs_dye_separation`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.GroupoidCohomologyAndGerbes

open CategoryTheory InfoGeometry.Categorical
open InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
open InfoGeometry.OperatorAlgebra.CartanWeylGroupoid
open InfoGeometry.OperatorAlgebra.GerbeTwistedCurvatureTorsion
open InfoGeometry.Categorical.ProjectionLatticeAndDye

/-! ### 1. `H²(R, 𝕋)` Coboundary Equivalence and `GroupoidH2Class` -/

section GroupoidH2
universe u

@[ext]
structure NormalizedGroupoidOneCochain (R : CountableMeasuredEquivRelation.{u}) where
  toFun : RelPair R.rel → Circle
  measurable_toFun : Measurable toFun
  diag_eq_one : ∀ x : R.X, toFun ⟨(x, x), R.equiv.refl x⟩ = 1

instance (R : CountableMeasuredEquivRelation.{u}) : CommGroup (NormalizedGroupoidOneCochain R) where
  mul b₁ b₂ := ⟨fun p => b₁.toFun p * b₂.toFun p, b₁.measurable_toFun.mul b₂.measurable_toFun,
    fun x => by simp [b₁.diag_eq_one x, b₂.diag_eq_one x]⟩
  mul_assoc _ _ _ := NormalizedGroupoidOneCochain.ext (funext fun _ => mul_assoc _ _ _)
  one := ⟨fun _ => 1, measurable_const, fun _ => rfl⟩
  one_mul _ := NormalizedGroupoidOneCochain.ext (funext fun _ => one_mul _)
  mul_one _ := NormalizedGroupoidOneCochain.ext (funext fun _ => mul_one _)
  inv b := ⟨fun p => (b.toFun p)⁻¹, b.measurable_toFun.inv, fun x => by simp [b.diag_eq_one x]⟩
  inv_mul_cancel _ := NormalizedGroupoidOneCochain.ext (funext fun _ => inv_mul_cancel _)
  mul_comm _ _ := NormalizedGroupoidOneCochain.ext (funext fun _ => mul_comm _ _)
def twoPointOneCochainWitness : NormalizedGroupoidOneCochain twoPointNonUnimodularRelation := 1
private lemma circle_coboundary_eq (a b c d e f : Circle) :
    (a * b * c⁻¹) * (c * d * e⁻¹) = (a * f * e⁻¹) * (b * d * f⁻¹) := by
  have h1 : (a * b * c⁻¹) * (c * d * e⁻¹) = (c⁻¹ * c) * (a * b * d * e⁻¹) := by ac_rfl
  have h2 : (a * f * e⁻¹) * (b * d * f⁻¹) = (f * f⁻¹) * (a * b * d * e⁻¹) := by ac_rfl
  rw [h1, h2, inv_mul_cancel, mul_inv_cancel, one_mul]

/-- Coboundary `(∂b)(x, y, z) = b(x, y) * b(y, z) * (b(x, z))⁻¹`. -/
def coboundaryTwoCocycle {R : CountableMeasuredEquivRelation.{u}}
    (b : NormalizedGroupoidOneCochain R) : NormalizedGroupoidTwoCocycle R :=
  NormalizedGroupoidTwoCocycle.mk
    (fun t => b.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ * b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ *
      (b.toFun ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩)⁻¹)
    (((b.measurable_toFun.comp <| Measurable.subtype_mk <|
        (measurable_fst.comp measurable_subtype_coe).prodMk
          (measurable_fst.comp (measurable_snd.comp measurable_subtype_coe))).mul
      (b.measurable_toFun.comp <| Measurable.subtype_mk <|
        measurable_snd.comp measurable_subtype_coe)).mul
      (b.measurable_toFun.comp <| Measurable.subtype_mk <|
        (measurable_fst.comp measurable_subtype_coe).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_subtype_coe))).inv)
    (fun _ _ _ _ _ _ _ => circle_coboundary_eq _ _ _ _ _ _)
    (fun x _ _ => by dsimp only; rw [b.diag_eq_one x, one_mul, mul_inv_cancel])
    (fun _ y _ => by dsimp only; rw [b.diag_eq_one y, mul_one, mul_inv_cancel])
instance instCommGroupNormalizedGroupoidTwoCocycle (R : CountableMeasuredEquivRelation.{u}) :
    CommGroup (NormalizedGroupoidTwoCocycle R) where
  mul σ₁ σ₂ := NormalizedGroupoidTwoCocycle.mk (fun t => σ₁.toFun t * σ₂.toFun t)
    (σ₁.measurable_toFun.mul σ₂.measurable_toFun)
    (fun x y z w hxy hyz hzw => by rw [mul_mul_mul_comm,
      σ₁.cocycle_identity x y z w hxy hyz hzw, σ₂.cocycle_identity x y z w hxy hyz hzw, ← mul_mul_mul_comm])
    (fun x y hxy => by rw [σ₁.norm_left x y hxy, σ₂.norm_left x y hxy, mul_one])
    (fun x y hxy => by rw [σ₁.norm_right x y hxy, σ₂.norm_right x y hxy, mul_one])
  mul_assoc _ _ _ := Subtype.ext (funext fun _ => mul_assoc _ _ _)
  one := trivialTwoCocycle R; one_mul _ := Subtype.ext (funext fun _ => one_mul _)
  mul_one _ := Subtype.ext (funext fun _ => mul_one _)
  inv σ := NormalizedGroupoidTwoCocycle.mk (fun t => (σ.toFun t)⁻¹) σ.measurable_toFun.inv
    (fun x y z w hxy hyz hzw => by rw [← mul_inv, ← mul_inv, σ.cocycle_identity x y z w hxy hyz hzw])
    (fun x y hxy => by rw [σ.norm_left x y hxy, inv_one])
    (fun x y hxy => by rw [σ.norm_right x y hxy, inv_one])
  inv_mul_cancel _ := Subtype.ext (funext fun _ => inv_mul_cancel _)
  mul_comm _ _ := Subtype.ext (funext fun _ => mul_comm _ _)
def coboundaryHom (R : CountableMeasuredEquivRelation.{u}) :
    NormalizedGroupoidOneCochain R →* NormalizedGroupoidTwoCocycle R where
  toFun := coboundaryTwoCocycle
  map_one' := Subtype.ext (funext fun _ => by change (1 : Circle) * 1 * 1⁻¹ = 1; simp)
  map_mul' b₁ b₂ := Subtype.ext (funext fun t => by
    change (b₁.toFun _ * b₂.toFun _) * (b₁.toFun _ * b₂.toFun _) * (b₁.toFun _ * b₂.toFun _)⁻¹ =
      (b₁.toFun _ * b₁.toFun _ * (b₁.toFun _)⁻¹) * (b₂.toFun _ * b₂.toFun _ * (b₂.toFun _)⁻¹)
    simp [mul_inv_rev]; ac_rfl)

/-- Groupoid 2nd cohomology `H²(R, 𝕋)` (M3→M5 interface contract). -/
abbrev GroupoidH2Class (R : CountableMeasuredEquivRelation.{u}) : Type _ :=
  NormalizedGroupoidTwoCocycle R ⧸ (coboundaryHom R).range
/-- Morita triviality: any cocycle with a measurable basepoint cone is `1` in `GroupoidH2Class R`. -/
theorem groupoidH2Class_eq_one_of_basepoint {R : CountableMeasuredEquivRelation.{u}}
    (x₀ : R.X) (htrans : ∀ x : R.X, R.rel x₀ x) (σ : NormalizedGroupoidTwoCocycle R)
    (hmeas : Measurable (fun p : RelPair R.rel =>
      σ.toFun ⟨(x₀, p.1.1, p.1.2), htrans p.1.1, p.2⟩)) :
    (QuotientGroup.mk σ : GroupoidH2Class R) = 1 := by
  rw [QuotientGroup.eq_one_iff]
  refine ⟨⟨fun p => σ.toFun ⟨(x₀, p.1.1, p.1.2), htrans p.1.1, p.2⟩, hmeas, fun x =>
    σ.norm_right x₀ x (htrans x)⟩, ?_⟩
  refine Subtype.ext (funext fun t => ?_)
  have hid := σ.cocycle_identity x₀ t.1.1 t.1.2.1 t.1.2.2 (htrans t.1.1) t.2.1 t.2.2
  change σ.toFun ⟨(x₀, t.1.1, t.1.2.1), htrans t.1.1, t.2.1⟩ *
      σ.toFun ⟨(x₀, t.1.2.1, t.1.2.2), htrans t.1.2.1, t.2.2⟩ *
      (σ.toFun ⟨(x₀, t.1.1, t.1.2.2), htrans t.1.1, R.equiv.trans t.2.1 t.2.2⟩)⁻¹ = σ.toFun t
  rw [hid, show (⟨(t.1.1, t.1.2.1, t.1.2.2), t.2.1, t.2.2⟩ : RelTriple R.rel) = t from rfl,
    mul_right_comm, mul_inv_cancel, one_mul]
theorem kleinFourTwoCocycle_groupoidH2Class_eq_one :
    (QuotientGroup.mk kleinFourTwoCocycle : GroupoidH2Class kleinFourRelation) = 1 := by
  let _ : MeasurableSpace kleinFourRelation.X := kleinFourRelation.2.1
  let _ : Countable kleinFourRelation.X := inferInstanceAs (Countable (Fin 2 × Fin 2))
  let _ : MeasurableSingletonClass kleinFourRelation.X := ⟨fun _ => trivial⟩
  exact groupoidH2Class_eq_one_of_basepoint (kleinFourPt (0, 0)) (fun _ => trivial)
    kleinFourTwoCocycle (measurable_of_countable _)
/-- Cocycle extraction and `b`-gauge invariance on `CentralCircleTwist (PairRelObj R)`. -/
theorem groupoidH2Class_of_measurableTwistSection {R : CountableMeasuredEquivRelation.{u}}
    [Countable R.X] [MeasurableSingletonClass R.X] (T : CentralCircleTwist (PairRelObj R))
    (s : ∀ {x y : PairRelObj R}, (x ⟶ y) →
      @Quiver.Hom (TwistObj (PairRelObj R))
        T.instTwistGroupoid.toCategory.toQuiver (TwistObj.mk x) (TwistObj.mk y))
    (hs_proj : ∀ {x y : PairRelObj R} (f : x ⟶ y), letI := T.instTwistGroupoid
      T.proj.map (s f) = CategoryTheory.eqToHom (T.proj_obj (TwistObj.mk x)) ≫ f ≫
        CategoryTheory.eqToHom ((T.proj_obj (TwistObj.mk y)).symm))
    (hs_id : ∀ x : PairRelObj R, s (𝟙 x) = T.incl x 1) (b : NormalizedGroupoidOneCochain R) :
    let _ := T.instTwistGroupoid
    let s' : ∀ {x y : PairRelObj R}, (x ⟶ y) → (TwistObj.mk x ⟶ TwistObj.mk y) :=
      fun {x y} f => T.incl x (b.toFun ⟨(x.point, y.point), f.down⟩) ≫ s f
    ∃ σ σ' : NormalizedGroupoidTwoCocycle R,
      (∀ t : RelTriple R.rel, T.incl (PairRelObj.mk t.1.1) (σ.toFun t) =
        s (⟨t.2.1⟩ : PairRelObj.mk t.1.1 ⟶ PairRelObj.mk t.1.2.1) ≫
          s (⟨t.2.2⟩ : PairRelObj.mk t.1.2.1 ⟶ PairRelObj.mk t.1.2.2) ≫
          CategoryTheory.Groupoid.inv (s (⟨R.equiv.trans t.2.1 t.2.2⟩ : PairRelObj.mk t.1.1 ⟶ PairRelObj.mk t.1.2.2))) ∧
      (∀ t : RelTriple R.rel, T.incl (PairRelObj.mk t.1.1) (σ'.toFun t) =
        s' (⟨t.2.1⟩ : PairRelObj.mk t.1.1 ⟶ PairRelObj.mk t.1.2.1) ≫
          s' (⟨t.2.2⟩ : PairRelObj.mk t.1.2.1 ⟶ PairRelObj.mk t.1.2.2) ≫
          CategoryTheory.Groupoid.inv (s' (⟨R.equiv.trans t.2.1 t.2.2⟩ : PairRelObj.mk t.1.1 ⟶ PairRelObj.mk t.1.2.2))) ∧
      (QuotientGroup.mk σ' : GroupoidH2Class R) = QuotientGroup.mk σ := by
  let _ := T.instTwistGroupoid
  let hom {x y : R.X} (h : R.rel x y) : PairRelObj.mk x ⟶ PairRelObj.mk y := ⟨h⟩
  obtain ⟨c, hcob, hcL, hcR, hcoc⟩ := twist_twoCocycle_of_section T s hs_proj hs_id
  let σ := NormalizedGroupoidTwoCocycle.mk (fun t => c (hom t.2.1) (hom t.2.2))
    (measurable_of_countable _) (fun _ _ _ _ hxy hyz hzw => hcoc (hom hxy) (hom hyz) (hom hzw))
    (fun _ _ hxy => hcL (hom hxy)) (fun _ _ hxy => hcR (hom hxy))
  have hb1 : (QuotientGroup.mk (coboundaryTwoCocycle b) : GroupoidH2Class R) = 1 :=
    (QuotientGroup.eq_one_iff (coboundaryTwoCocycle b)).mpr ⟨b, rfl⟩
  refine ⟨σ, coboundaryTwoCocycle b * σ, fun t => hcob (hom t.2.1) (hom t.2.2), fun t => ?_,
    by rw [QuotientGroup.mk_mul, hb1, one_mul]⟩
  have hm : ∀ (p : PairRelObj R) (u v : Circle), T.incl p (u * v) = T.incl p u ≫ T.incl p v :=
    fun p u v => by rw [map_mul]; rfl
  have hi : ∀ (p q : PairRelObj R) (u : Circle) (f : TwistObj.mk p ⟶ TwistObj.mk q),
      CategoryTheory.Groupoid.inv (T.incl p u ≫ f) = CategoryTheory.Groupoid.inv f ≫ T.incl p u⁻¹ :=
    fun p q u f => by simp [CategoryTheory.Groupoid.inv_eq_inv]
  have hmove : ∀ {p q r : PairRelObj R} (u : Circle) (f : TwistObj.mk p ⟶ TwistObj.mk q)
      (g : TwistObj.mk q ⟶ TwistObj.mk r), f ≫ (T.incl q u ≫ g) = T.incl p u ≫ f ≫ g := by
    intro p q r u f g; rw [← CategoryTheory.Category.assoc, ← T.central u f, CategoryTheory.Category.assoc]
  rw [show (coboundaryTwoCocycle b * σ).toFun t =
      (b.toFun ⟨(t.1.1, t.1.2.1), t.2.1⟩ * b.toFun ⟨(t.1.2.1, t.1.2.2), t.2.2⟩ *
        (b.toFun ⟨(t.1.1, t.1.2.2), R.equiv.trans t.2.1 t.2.2⟩)⁻¹) * c (hom t.2.1) (hom t.2.2) from rfl,
    hm, hm, hm, hcob (hom t.2.1) (hom t.2.2), hi]
  simp only [CategoryTheory.Category.assoc]
  rw [← T.central _ (CategoryTheory.Groupoid.inv (s (hom (R.equiv.trans t.2.1 t.2.2)))),
    hmove _ (s (hom t.2.2)), hmove _ (s (hom t.2.1)), hmove _ (s (hom t.2.1))]
  rfl
end GroupoidH2
/-! ### 2. Bridge to Mathlib `groupCohomology.LowDegree` (`d₁₂`, `d₂₃`, `H2`) -/
section GroupCohomologyBridge
@[ext] structure NormalizedGroupTwoCocycle (G : Type) [Group G] where
  toFun : G × G → Circle
  cocycle : ∀ g h j : G, toFun (g, h) * toFun (g * h, j) = toFun (g, h * j) * toFun (h, j)
  norm_left : ∀ g : G, toFun (1, g) = 1
  norm_right : ∀ g : G, toFun (g, 1) = 1
instance {G : Type} [Group G] : CommGroup (NormalizedGroupTwoCocycle G) where
  mul c₁ c₂ := ⟨fun p => c₁.toFun p * c₂.toFun p, fun g h j => by rw [mul_mul_mul_comm, c₁.cocycle g h j, c₂.cocycle g h j, ← mul_mul_mul_comm],
    fun _ => by simp [c₁.norm_left, c₂.norm_left], fun _ => by simp [c₁.norm_right, c₂.norm_right]⟩
  mul_assoc _ _ _ := NormalizedGroupTwoCocycle.ext (funext fun _ => mul_assoc _ _ _)
  one := ⟨fun _ => 1, fun _ _ _ => by simp, fun _ => rfl, fun _ => rfl⟩
  one_mul _ := NormalizedGroupTwoCocycle.ext (funext fun _ => one_mul _)
  mul_one _ := NormalizedGroupTwoCocycle.ext (funext fun _ => mul_one _)
  inv c := ⟨fun p => (c.toFun p)⁻¹, fun g h j => by rw [← mul_inv, ← mul_inv, c.cocycle g h j],
    fun _ => by simp [c.norm_left], fun _ => by simp [c.norm_right]⟩
  inv_mul_cancel _ := NormalizedGroupTwoCocycle.ext (funext fun _ => inv_mul_cancel _)
  mul_comm _ _ := NormalizedGroupTwoCocycle.ext (funext fun _ => mul_comm _ _)
instance : Inhabited (NormalizedGroupTwoCocycle Unit) := ⟨1⟩
def unitOneSubgroup (G : Type) [Group G] : Subgroup (G → Circle) where
  carrier := {b | b 1 = 1}
  mul_mem' {a c} ha hc := by change a 1 * c 1 = 1; rw [show a 1 = 1 from ha, show c 1 = 1 from hc, mul_one]
  one_mem' := rfl
  inv_mem' {a} ha := by change (a 1)⁻¹ = 1; rw [show a 1 = 1 from ha, inv_one]
def groupCoboundaryHom (G : Type) [Group G] : unitOneSubgroup G →* NormalizedGroupTwoCocycle G where
  toFun b := ⟨fun p => b.1 p.1 * b.1 p.2 * (b.1 (p.1 * p.2))⁻¹,
    fun g h j => by dsimp only; rw [mul_assoc g h j]; exact circle_coboundary_eq _ _ _ _ _ _,
    fun g => by simp [show b.1 1 = 1 from b.2], fun g => by simp [show b.1 1 = 1 from b.2]⟩
  map_one' := by apply NormalizedGroupTwoCocycle.ext; funext ⟨_, _⟩; change (1 : Circle) * 1 * 1⁻¹ = 1; simp
  map_mul' b₁ b₂ := by
    apply NormalizedGroupTwoCocycle.ext; funext ⟨g, h⟩; change (b₁.1 g * b₂.1 g) * (b₁.1 h * b₂.1 h) * _ = _ * _
    simp [mul_inv_rev, mul_assoc]; ac_rfl
abbrev GroupH2Class (G : Type) [Group G] : Type := NormalizedGroupTwoCocycle G ⧸ (groupCoboundaryHom G).range
def toLowDegreeCocycle₂ {G : Type} [Group G] (c : NormalizedGroupTwoCocycle G) :
    groupCohomology.cocycles₂ (Rep.trivial ℤ G (Additive Circle)) :=
  ⟨fun p => Additive.ofMul (c.toFun p), by
    change (groupCohomology.d₂₃ (Rep.trivial ℤ G (Additive Circle))).hom (fun p => Additive.ofMul (c.toFun p)) = 0
    funext ⟨g, h, j⟩
    change Additive.ofMul (c.toFun (h, j)) - Additive.ofMul (c.toFun (g * h, j)) +
        Additive.ofMul (c.toFun (g, h * j)) - Additive.ofMul (c.toFun (g, h)) = 0
    simp only [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul, ← ofMul_one]; congr 1
    calc c.toFun (h, j) * (c.toFun (g * h, j))⁻¹ * c.toFun (g, h * j) * (c.toFun (g, h))⁻¹
        = (c.toFun (g, h * j) * c.toFun (h, j)) * (c.toFun (g, h) * c.toFun (g * h, j))⁻¹ := by
            rw [mul_inv_rev]; ac_rfl
      _ = 1 := by rw [c.cocycle g h j, mul_inv_cancel]⟩
theorem mem_coboundaryRange_iff_mem_coboundaries₂ {G : Type} [Group G] (c : NormalizedGroupTwoCocycle G) :
    c ∈ (groupCoboundaryHom G).range ↔
      (toLowDegreeCocycle₂ c : G × G → Additive Circle) ∈
        groupCohomology.coboundaries₂ (Rep.trivial ℤ G (Additive Circle)) := by
  constructor
  · rintro ⟨⟨b, _⟩, rfl⟩; refine ⟨fun g => Additive.ofMul (b g), funext fun ⟨g, h⟩ => ?_⟩
    change Additive.ofMul (b h) - Additive.ofMul (b (g * h)) + Additive.ofMul (b g) =
      Additive.ofMul (b g * b h * (b (g * h))⁻¹)
    rw [sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul, ← ofMul_mul]; congr 1; ac_rfl
  · rintro ⟨b', hb'⟩
    let b'' : G → Additive Circle := b'
    have h11 : b'' 1 - b'' (1 * 1) + b'' 1 = Additive.ofMul (c.toFun (1, 1)) := congrFun hb' (1, 1)
    rw [mul_one, c.norm_left, ofMul_one, sub_self, zero_add] at h11
    refine ⟨⟨fun g => Additive.toMul (b'' g), show Additive.toMul (b'' 1) = 1 by rw [h11]; rfl⟩, ?_⟩
    apply NormalizedGroupTwoCocycle.ext; funext ⟨g, h⟩
    have hgh := congrArg Additive.toMul (congrFun hb' (g, h))
    change Additive.toMul (b'' h - b'' (g * h) + b'' g) = Additive.toMul (Additive.ofMul (c.toFun (g, h))) at hgh
    rw [toMul_add, toMul_sub, toMul_ofMul] at hgh
    change Additive.toMul (b'' g) * Additive.toMul (b'' h) * (Additive.toMul (b'' (g * h)))⁻¹ = c.toFun (g, h)
    rw [← hgh, div_eq_mul_inv]; ac_rfl
def groupH2ToMathlibH2 (G : Type) [Group G] :
    GroupH2Class G →* Multiplicative (groupCohomology.H2 (Rep.trivial ℤ G (Additive Circle))) :=
  QuotientGroup.lift (groupCoboundaryHom G).range
    { toFun := fun c => Multiplicative.ofAdd (groupCohomology.H2π _ (toLowDegreeCocycle₂ c))
      map_one' := by
        change Multiplicative.ofAdd (groupCohomology.H2π _ (toLowDegreeCocycle₂ 1)) = 1
        rw [← ofAdd_zero]; congr 1; rw [groupCohomology.H2π_eq_zero_iff, ← mem_coboundaryRange_iff_mem_coboundaries₂]; exact one_mem _
      map_mul' := fun _ _ => by rw [← ofAdd_add, ← map_add]; congr 2 }
    (fun c hc => by
      change Multiplicative.ofAdd (groupCohomology.H2π _ (toLowDegreeCocycle₂ c)) = 1
      rw [← ofAdd_zero]; congr 1; rw [groupCohomology.H2π_eq_zero_iff, ← mem_coboundaryRange_iff_mem_coboundaries₂]; exact hc)
theorem groupH2ToMathlibH2_injective (G : Type) [Group G] : Function.Injective (groupH2ToMathlibH2 G) :=
  (injective_iff_map_eq_one _).mpr fun q hq => QuotientGroup.induction_on q (fun c hc => by
    rw [QuotientGroup.eq_one_iff, mem_coboundaryRange_iff_mem_coboundaries₂, ← groupCohomology.H2π_eq_zero_iff]
    exact congrArg Multiplicative.toAdd hc) hq
def kleinFourGroupTwoCocycle : NormalizedGroupTwoCocycle (Multiplicative (Fin 2 × Fin 2)) where
  toFun p := kleinFourBicharacter (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)
  cocycle g h j := by
    rcases h₁ : Multiplicative.toAdd g with ⟨a₁, a₂⟩
    rcases h₂ : Multiplicative.toAdd h with ⟨b₁, b₂⟩
    rcases h₃ : Multiplicative.toAdd j with ⟨c₁, c₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> fin_cases c₁ <;> fin_cases c₂ <;>
      simp [kleinFourBicharacter, h₁, h₂, h₃]
  norm_left _ := by simp [kleinFourBicharacter]
  norm_right _ := by simp [kleinFourBicharacter]
theorem kleinFourGroupTwoCocycle_mathlibH2_ne_zero :
    groupCohomology.H2π (Rep.trivial ℤ (Multiplicative (Fin 2 × Fin 2)) (Additive Circle))
      (toLowDegreeCocycle₂ kleinFourGroupTwoCocycle) ≠ 0 := by
  intro h0; rw [groupCohomology.H2π_eq_zero_iff, ← mem_coboundaryRange_iff_mem_coboundaries₂] at h0
  rcases h0 with ⟨⟨b, _⟩, hb⟩
  let u : Multiplicative (Fin 2 × Fin 2) := Multiplicative.ofAdd (1, 0)
  let v : Multiplicative (Fin 2 × Fin 2) := Multiplicative.ofAdd (0, 1)
  have hu := congrArg (fun c : NormalizedGroupTwoCocycle _ => c.toFun (u, v)) hb
  have hv := congrArg (fun c : NormalizedGroupTwoCocycle _ => c.toFun (v, u)) hb
  dsimp [groupCoboundaryHom] at hu hv
  have heq : kleinFourGroupTwoCocycle.toFun (u, v) = kleinFourGroupTwoCocycle.toFun (v, u) := by
    rw [← hu, ← hv, mul_comm (b u) (b v), mul_comm u v]
  simp only [kleinFourGroupTwoCocycle, u, v, kleinFourBicharacter] at heq
  have h1 := congrArg (fun z : Circle => (z : ℂ)) heq
  norm_num at h1
end GroupCohomologyBridge
/-! ### 3. Čech `U(1)` Bundle-Gerbe 3-Cocycle (`CechBundleGerbe3Cocycle`) & Dixmier–Douady Shift -/
section CechBundleGerbes
structure CechBundleGerbe3Cocycle (X I : Type*) (U : I → Set X) where
  g : ∀ i j k : I, {x : X // x ∈ U i ∩ U j ∩ U k} → Circle
  cocycle_four : ∀ (i j k l : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l),
    g j k l ⟨x, ⟨hj, hk⟩, hl⟩ * (g i k l ⟨x, ⟨hi, hk⟩, hl⟩)⁻¹ *
      g i j l ⟨x, ⟨hi, hj⟩, hl⟩ * (g i j k ⟨x, ⟨hi, hj⟩, hk⟩)⁻¹ = 1
def trivialCechBundleGerbe3Cocycle (X I : Type*) (U : I → Set X) : CechBundleGerbe3Cocycle X I U :=
  ⟨fun _ _ _ _ => 1, fun _ _ _ _ _ _ _ _ _ => by simp⟩
instance : Inhabited (CechBundleGerbe3Cocycle Unit Unit (fun _ => Set.univ)) :=
  ⟨trivialCechBundleGerbe3Cocycle Unit Unit (fun _ => Set.univ)⟩
def cechBundleGerbe_of_centralGerbeDefect {X I G : Type*} [Group G] (U : I → Set X)
    (ι : Circle →* G) (hinj : Function.Injective ι) (hcent : ∀ z : Circle, ∀ y : G, y * ι z = ι z * y)
    (ψ : ∀ i j : I, {x : X // x ∈ U i ∩ U j} → G)
    (g : ∀ i j k : I, {x : X // x ∈ U i ∩ U j ∩ U k} → Circle)
    (hg : ∀ (i j k : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k),
      gerbeDefect (ψ i j ⟨x, hi, hj⟩) (ψ j k ⟨x, hj, hk⟩) (ψ i k ⟨x, hi, hk⟩) = ι (g i j k ⟨x, ⟨hi, hj⟩, hk⟩)) :
    CechBundleGerbe3Cocycle X I U :=
  ⟨g, fun i j k l x hi hj hk hl => by
    have htet := gerbeDefect_tetrahedral (ψ i j ⟨x, hi, hj⟩) (ψ j k ⟨x, hj, hk⟩)
      (ψ k l ⟨x, hk, hl⟩) (ψ i k ⟨x, hi, hk⟩) (ψ j l ⟨x, hj, hl⟩) (ψ i l ⟨x, hi, hl⟩)
    rw [hg i j k x hi hj hk, hg i k l x hi hk hl, hg j k l x hj hk hl, hg i j l x hi hj hl] at htet
    have hc : conjugate (ψ i j ⟨x, hi, hj⟩) (ι (g j k l ⟨x, ⟨hj, hk⟩, hl⟩)) = ι (g j k l ⟨x, ⟨hj, hk⟩, hl⟩) := by simp [conjugate, hcent]
    rw [hc, ← map_mul, ← map_mul] at htet
    calc g j k l ⟨x, ⟨hj, hk⟩, hl⟩ * (g i k l ⟨x, ⟨hi, hk⟩, hl⟩)⁻¹ *
          g i j l ⟨x, ⟨hi, hj⟩, hl⟩ * (g i j k ⟨x, ⟨hi, hj⟩, hk⟩)⁻¹
        = (g j k l ⟨x, ⟨hj, hk⟩, hl⟩ * g i j l ⟨x, ⟨hi, hj⟩, hl⟩) *
            (g i j k ⟨x, ⟨hi, hj⟩, hk⟩ * g i k l ⟨x, ⟨hi, hk⟩, hl⟩)⁻¹ := by rw [mul_inv_rev]; ac_rfl
      _ = 1 := by rw [← hinj htet, mul_inv_cancel]⟩
structure CechBundleGerbeLift {X I : Type*} {U : I → Set X} (C : CechBundleGerbe3Cocycle X I U) where
  l : ∀ i j k : I, {x : X // x ∈ U i ∩ U j ∩ U k} → ℝ
  fourierChar_eq : ∀ i j k x, Real.fourierChar (l i j k x) = C.g i j k x
def canonicalCechBundleGerbeLift {X I : Type*} {U : I → Set X} (C : CechBundleGerbe3Cocycle X I U) : CechBundleGerbeLift C where
  l i j k x := (C.g i j k x : ℂ).arg / (2 * Real.pi)
  fourierChar_eq i j k x := by
    change Circle.exp (2 * Real.pi * ((C.g i j k x : ℂ).arg / (2 * Real.pi))) = C.g i j k x
    rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero), Circle.exp_arg]
instance : Inhabited (CechBundleGerbeLift (default : CechBundleGerbe3Cocycle Unit Unit (fun _ => Set.univ))) :=
  ⟨canonicalCechBundleGerbeLift default⟩
def intCechDelta3 {I : Type*} (c : I → I → I → ℤ) (i j k l : I) : ℤ := c j k l - c i k l + c i j l - c i j k
private lemma cech_lift_exp_one {X I : Type*} {U : I → Set X} {C : CechBundleGerbe3Cocycle X I U}
    (L : CechBundleGerbeLift C) (i j k l : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) :
    Circle.exp (2 * Real.pi * (L.l j k l ⟨x, ⟨hj, hk⟩, hl⟩ - L.l i k l ⟨x, ⟨hi, hk⟩, hl⟩ +
      L.l i j l ⟨x, ⟨hi, hj⟩, hl⟩ - L.l i j k ⟨x, ⟨hi, hj⟩, hk⟩)) = 1 := by
  have hexp : ∀ r : ℝ, Real.fourierChar r = Circle.exp (2 * Real.pi * r) := fun _ => rfl
  rw [show 2 * Real.pi * (L.l j k l _ - L.l i k l _ + L.l i j l _ - L.l i j k _) =
      2 * Real.pi * L.l j k l _ - 2 * Real.pi * L.l i k l _ + 2 * Real.pi * L.l i j l _ - 2 * Real.pi * L.l i j k _ by ring,
    Circle.exp_sub, Circle.exp_add, Circle.exp_sub, ← hexp, ← hexp, ← hexp, ← hexp,
    L.fourierChar_eq, L.fourierChar_eq, L.fourierChar_eq, L.fourierChar_eq]
  simpa [div_eq_mul_inv] using C.cocycle_four i j k l x hi hj hk hl
def dixmierDouadyInt3Cocycle {X I : Type*} {U : I → Set X} {C : CechBundleGerbe3Cocycle X I U}
    (L : CechBundleGerbeLift C) (i j k l : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) : ℤ :=
  Classical.choose <| Circle.exp_eq_one.mp (cech_lift_exp_one L i j k l x hi hj hk hl)
theorem dixmierDouadyInt3Cocycle_spec {X I : Type*} {U : I → Set X} {C : CechBundleGerbe3Cocycle X I U}
    (L : CechBundleGerbeLift C) (i j k l : I) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) :
    ((dixmierDouadyInt3Cocycle L i j k l x hi hj hk hl : ℤ) : ℝ) =
      L.l j k l ⟨x, ⟨hj, hk⟩, hl⟩ - L.l i k l ⟨x, ⟨hi, hk⟩, hl⟩ + L.l i j l ⟨x, ⟨hi, hj⟩, hl⟩ - L.l i j k ⟨x, ⟨hi, hj⟩, hk⟩ :=
  mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) <|
    calc (2 * Real.pi * (dixmierDouadyInt3Cocycle L i j k l x hi hj hk hl : ℝ))
        = (dixmierDouadyInt3Cocycle L i j k l x hi hj hk hl : ℝ) * (2 * Real.pi) := mul_comm _ _
      _ = 2 * Real.pi * (L.l j k l ⟨x, ⟨hj, hk⟩, hl⟩ - L.l i k l ⟨x, ⟨hi, hk⟩, hl⟩ +
          L.l i j l ⟨x, ⟨hi, hj⟩, hl⟩ - L.l i j k ⟨x, ⟨hi, hj⟩, hk⟩) :=
        (Classical.choose_spec (Circle.exp_eq_one.mp (cech_lift_exp_one L i j k l x hi hj hk hl))).symm
theorem dixmierDouadyInt3Cocycle_five_fold {X I : Type*} {U : I → Set X}
    {C : CechBundleGerbe3Cocycle X I U} (L : CechBundleGerbeLift C) (i j k l m : I) (x : X)
    (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l) (hm : x ∈ U m) :
    dixmierDouadyInt3Cocycle L j k l m x hj hk hl hm - dixmierDouadyInt3Cocycle L i k l m x hi hk hl hm +
      dixmierDouadyInt3Cocycle L i j l m x hi hj hl hm - dixmierDouadyInt3Cocycle L i j k m x hi hj hk hm +
      dixmierDouadyInt3Cocycle L i j k l x hi hj hk hl = 0 := by
  rw [← Int.cast_inj (α := ℝ)]; push_cast; simp only [dixmierDouadyInt3Cocycle_spec]; ring
theorem dixmierDouadyInt3Cocycle_sheet_shift {X I : Type*} {U : I → Set X}
    {C : CechBundleGerbe3Cocycle X I U} (L : CechBundleGerbeLift C)
    (n : ∀ i j k : I, {x : X // x ∈ U i ∩ U j ∩ U k} → ℤ) :
    let L' : CechBundleGerbeLift C :=
      { l := fun i j k x => L.l i j k x + (n i j k x : ℝ)
        fourierChar_eq := fun i j k x => by
          change Circle.exp (2 * Real.pi * (L.l i j k x + (n i j k x : ℝ))) = C.g i j k x
          rw [mul_add, Circle.exp_add, Circle.exp_two_pi_mul_int, mul_one]; exact L.fourierChar_eq i j k x }
    ∀ i j k l x (hi : x ∈ U i) (hj : x ∈ U j) (hk : x ∈ U k) (hl : x ∈ U l),
      dixmierDouadyInt3Cocycle L' i j k l x hi hj hk hl =
        dixmierDouadyInt3Cocycle L i j k l x hi hj hk hl +
          (n j k l ⟨x, ⟨hj, hk⟩, hl⟩ - n i k l ⟨x, ⟨hi, hk⟩, hl⟩ +
            n i j l ⟨x, ⟨hi, hj⟩, hl⟩ - n i j k ⟨x, ⟨hi, hj⟩, hk⟩) := by
  intro L' i j k l x hi hj hk hl; rw [← Int.cast_inj (α := ℝ)]; push_cast
  rw [dixmierDouadyInt3Cocycle_spec L', dixmierDouadyInt3Cocycle_spec L]; dsimp [L']; ring
def partialDelta4Cover (i : Fin 5) : Set (Fin 5) := {x : Fin 5 | x ≠ i}
def boundary4Sum (d : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ) : ℤ :=
  d 1 2 3 4 - d 0 2 3 4 + d 0 1 3 4 - d 0 1 2 4 + d 0 1 2 3
theorem boundary4Sum_intCechDelta3 (c : Fin 5 → Fin 5 → Fin 5 → ℤ) :
    boundary4Sum (intCechDelta3 c) = 0 := by simp [boundary4Sum, intCechDelta3]; ring
open Classical in
theorem partialDelta4_dixmierDouady_ne_coboundary :
    let G := trivialCechBundleGerbe3Cocycle (Fin 5) (Fin 5) partialDelta4Cover
    let L : CechBundleGerbeLift G :=
      { l := fun i j k x => if i = 1 ∧ j = 2 ∧ k = 3 ∧ x.1 = 4 then 1 else 0
        fourierChar_eq := fun i j k x => by
          change Circle.exp (2 * Real.pi * _) = _
          by_cases h : i = 1 ∧ j = 2 ∧ k = 3 ∧ x.1 = 4 <;>
            simp [G, trivialCechBundleGerbe3Cocycle, h, Circle.exp_two_pi] }
    let d : Fin 5 → Fin 5 → Fin 5 → Fin 5 → ℤ := fun i j k l =>
      if hi : ∃ x : Fin 5, x ∈ partialDelta4Cover i ∩ partialDelta4Cover j ∩
          partialDelta4Cover k ∩ partialDelta4Cover l
      then let x := Classical.choose hi; let hx := Classical.choose_spec hi
        dixmierDouadyInt3Cocycle L i j k l x hx.1.1.1 hx.1.1.2 hx.1.2 hx.2
      else 0
    ∀ c : Fin 5 → Fin 5 → Fin 5 → ℤ, d ≠ intCechDelta3 c := by
  intro G L d c h; have hsum := congrArg boundary4Sum h; rw [boundary4Sum_intCechDelta3] at hsum
  have hu : ∀ {i j k l x0 : Fin 5} (v : ℤ) (hi : i ≠ x0) (hj : j ≠ x0) (hk : k ≠ x0) (hl : l ≠ x0),
      (∀ y : Fin 5, y ∈ partialDelta4Cover i ∩ partialDelta4Cover j ∩
        partialDelta4Cover k ∩ partialDelta4Cover l → y = x0) →
      (L.l j k l ⟨x0, ⟨⟨hj.symm, hk.symm⟩, hl.symm⟩⟩ - L.l i k l ⟨x0, ⟨⟨hi.symm, hk.symm⟩, hl.symm⟩⟩ +
        L.l i j l ⟨x0, ⟨⟨hi.symm, hj.symm⟩, hl.symm⟩⟩ - L.l i j k ⟨x0, ⟨⟨hi.symm, hj.symm⟩, hk.symm⟩⟩ =
        (v : ℝ)) → d i j k l = v := by
    intro i j k l x0 v hi hj hk hl huniq hv
    have hex : ∃ x : Fin 5, x ∈ partialDelta4Cover i ∩ partialDelta4Cover j ∩
        partialDelta4Cover k ∩ partialDelta4Cover l := ⟨x0, ⟨⟨⟨hi.symm, hj.symm⟩, hk.symm⟩, hl.symm⟩⟩
    have hpt : ∀ (y : Fin 5) (hy : y ∈ partialDelta4Cover i ∩ partialDelta4Cover j ∩
        partialDelta4Cover k ∩ partialDelta4Cover l), y = x0 →
        L.l j k l ⟨y, ⟨hy.1.1.2, hy.1.2⟩, hy.2⟩ - L.l i k l ⟨y, ⟨hy.1.1.1, hy.1.2⟩, hy.2⟩ +
          L.l i j l ⟨y, ⟨hy.1.1.1, hy.1.1.2⟩, hy.2⟩ - L.l i j k ⟨y, ⟨hy.1.1.1, hy.1.1.2⟩, hy.1.2⟩ = (v : ℝ) := by
      rintro y hy rfl; exact hv
    rw [← Int.cast_inj (α := ℝ), show d i j k l = dixmierDouadyInt3Cocycle L i j k l (Classical.choose hex)
        (Classical.choose_spec hex).1.1.1 (Classical.choose_spec hex).1.1.2
        (Classical.choose_spec hex).1.2 (Classical.choose_spec hex).2 from dite_eq_left_of_eq_true (eq_true hex),
      dixmierDouadyInt3Cocycle_spec]
    exact hpt (Classical.choose hex) (Classical.choose_spec hex) (huniq _ (Classical.choose_spec hex))
  have h1 := hu (i := 1) (j := 2) (k := 3) (l := 4) (x0 := 0) 0 (by decide) (by decide) (by decide) (by decide) (fun y hy => by fin_cases y <;> simp [partialDelta4Cover] at hy; rfl) (by simp [L])
  have h2 := hu (i := 0) (j := 2) (k := 3) (l := 4) (x0 := 1) 0 (by decide) (by decide) (by decide) (by decide) (fun y hy => by fin_cases y <;> simp [partialDelta4Cover] at hy; rfl) (by simp [L])
  have h3 := hu (i := 0) (j := 1) (k := 3) (l := 4) (x0 := 2) 0 (by decide) (by decide) (by decide) (by decide) (fun y hy => by fin_cases y <;> simp [partialDelta4Cover] at hy; rfl) (by simp [L])
  have h4 := hu (i := 0) (j := 1) (k := 2) (l := 4) (x0 := 3) 0 (by decide) (by decide) (by decide) (by decide) (fun y hy => by fin_cases y <;> simp [partialDelta4Cover] at hy; rfl) (by simp [L])
  have h5 := hu (i := 0) (j := 1) (k := 2) (l := 3) (x0 := 4) 1 (by decide) (by decide) (by decide) (by decide) (fun y hy => by fin_cases y <;> simp [partialDelta4Cover] at hy; rfl) (by simp [L])
  simp [boundary4Sum, h1, h2, h3, h4, h5] at hsum

end CechBundleGerbes

/-! ### 4. `BUCKET 3` Boundaries & Type `I₂` Separation Bridges -/

section Bucket3AndSeparations

/-- `[open debt (BUCKET 3)]` Jankov–von Neumann Borel measurable selection boundary. -/
structure BorelMeasurableSelectionBoundary (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] where
  stdX : StandardBorelSpace X
  stdY : StandardBorelSpace Y
  S : Set (X × Y)
  measurable_S : MeasurableSet S
  nonempty_fiber : ∀ x : X, ∃ y : Y, (x, y) ∈ S
  select : X → Y
  measurable_select : Measurable select
  mem_S : ∀ x : X, (x, select x) ∈ S
def unitBorelMeasurableSelectionBoundary : BorelMeasurableSelectionBoundary Unit Unit :=
  ⟨inferInstance, inferInstance, Set.univ, MeasurableSet.univ, fun _ => ⟨(), trivial⟩, fun _ => (), measurable_const, fun _ => trivial⟩
/-- `[open debt (BUCKET 3)]` Feldman–Moore II converse boundary (`WStarCartanPair` → `R`). -/
structure FeldmanMooreConverseBoundary (H : Type) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : WStarCartanPair H) where
  R : CountableMeasuredEquivRelation.{0}
  instCountable : Countable R.X
  instMeasSingleton : MeasurableSingletonClass R.X
  fmPackage : FeldmanMooreClassificationPackage
  fm_R_eq : fmPackage.R = R
  recon : WStarCartanReconstructionContract.{0, 0} P
def diagM2FeldmanMooreConverseBoundary : FeldmanMooreConverseBoundary H2C diagWStarCartanPairM2 :=
  ⟨twoPointNonUnimodularRelation, inferInstanceAs (Countable (Fin 2)), ⟨fun _ => trivial⟩,
    twoPointNonUnimodular_classificationPackage, rfl, diagM2WStarReconstructionContract⟩
theorem mathlib_standardBorel_disintegration_available
    (α Ω : Type*) [MeasurableSpace α] [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    (ρ : MeasureTheory.Measure (α × Ω)) [MeasureTheory.IsFiniteMeasure ρ] :
    ∃ κ : ProbabilityTheory.Kernel α Ω, MeasureTheory.Measure.compProd ρ.fst κ = ρ :=
  ⟨ρ.condKernel, MeasureTheory.Measure.disintegrate ρ ρ.condKernel⟩
/-- `[open debt (BUCKET 3)]` Infinite-dimensional Dye / Mackey–Gleason reconstruction boundary. -/
structure InfiniteDimDyeBoundary (M N : Type*) [Ring M] [StarRing M] [Algebra ℝ M]
    [Ring N] [StarRing N] [Algebra ℝ N] where
  noTypeI2_M : NoTypeI2Summand M
  noTypeI2_N : NoTypeI2Summand N
  orthoIso : OrthoIso M N
  pkg : DyeReconstructionPackage M N
  pkg_ortho_eq : pkg.orthoIso = orthoIso
def matrixGe3DyeBoundaryWitness : InfiniteDimDyeBoundary (Matrix (Fin 3) (Fin 3) ℂ) (Matrix (Fin 3) (Fin 3) ℂ) :=
  ⟨noTypeI2Summand_matrix_ge_3 3 (le_refl 3), noTypeI2Summand_matrix_ge_3 3 (le_refl 3),
    (DyeReconstructionPackage.transposeOnMatrixGe3 3 (le_refl 3)).orthoIso,
    DyeReconstructionPackage.transposeOnMatrixGe3 3 (le_refl 3), rfl⟩
/-- Type `I₂` (`M₂(ℂ)`) breaks Dye reconstruction while Cartan reconstruction,
Feldman–Moore classification, and nontrivial `Circle` twists persist. -/
theorem typeI2_cartan_vs_dye_separation :
    ¬ NoTypeI2Summand (Matrix (Fin 2) (Fin 2) ℂ) ∧
    (∃ θ : OrthoIso (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
      ∀ Φ : JordanStarHom ℂ (Matrix (Fin 2) (Fin 2) ℂ) (Matrix (Fin 2) (Fin 2) ℂ),
        ¬ ∀ p : PartialIsometryGroupoid.Projection (Matrix (Fin 2) (Fin 2) ℂ), Φ (p : _) = (θ p : _)) ∧
    Nonempty (WStarCartanReconstructionContract.{0, 0} diagWStarCartanPairM2) ∧
    Nonempty FeldmanMooreClassificationPackage ∧
    (QuotientGroup.mk kleinFourTwoCocycle : GroupoidH2Class kleinFourRelation) = 1 ∧
    groupCohomology.H2π (Rep.trivial ℤ (Multiplicative (Fin 2 × Fin 2)) (Additive Circle))
      (toLowDegreeCocycle₂ kleinFourGroupTwoCocycle) ≠ 0 :=
  ⟨not_noTypeI2Summand_M2,
    let ⟨θ, _, _, hC⟩ := m2_orthoisomorphism_nonJordan_counterexample; ⟨θ, hC⟩,
    ⟨diagM2WStarReconstructionContract⟩, ⟨twoPointNonUnimodular_classificationPackage⟩,
    kleinFourTwoCocycle_groupoidH2Class_eq_one, kleinFourGroupTwoCocycle_mathlibH2_ne_zero⟩

end Bucket3AndSeparations

end InfoGeometry.OperatorAlgebra.GroupoidCohomologyAndGerbes
