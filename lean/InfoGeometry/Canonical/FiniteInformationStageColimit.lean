/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Colimit.Module
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import InfoGeometry.Canonical.FiniteScalarLogLaplace
import InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
import InfoGeometry.Canonical.DirectedDomainColimitProjections

/-!
# Finite-Information Quantity Stages and Filtered Colimits

This module formalizes directed towers of finite-information quantity stages
with injective transition morphisms, their filtered inductive colimits, and
normalized `StrictProbability` refinement towers:

1. **Positive-Weight Information Stages**: `PositiveWeightStage` with strictly
   positive reference weights `weight : ι → ℝ`, bilinear Fisher-Rao pairing
   `weightFisherPair`, injective tangent pushforward `pushTangent`, contractive
   pullback retraction `pullTangent`, exact isometric preservation
   `weightFisherPair_pushTangent_eq`, and pullback contraction
   `weightFisherPair_pullTangent_le`.
2. **Filtered Colimit of Information Stages**: Packages a sequential tower
   `PositiveWeightTower` as a `DirectedRetractTower` from
   `DirectedDomainColimitProjections`, constructs `InfoTangentColimit`, lifts
   the stage Fisher-Rao forms to `colimitFisherPair` (symmetric,
   positive-semidefinite, strictly positive on nonzero elements, exact on
   every finite stage), and proves projection monotonicity
   `colimitInfoProj_fisher_le` and finite-stage Fisher stabilization
   `colimitInfoProj_fisher_stabilizes`.
3. **Normalized `StrictProbability` Refinement Towers**: Given a coarse-graining
   surjection `π : β → α` with injective section `s : α ↪ β` and fiber-sum
   compatibility, proves `scorePullback π` is injective and preserves
   expectation, variance, and Fisher score inner products, proves the
   Cauchy–Schwarz Fisher-Rao contraction `P_coarse.fisherPair (fiberSum π h)
   (fiberSum π h) ≤ P_fine.fisherPair h h` linked to
   `StrictProbability.twoSqrtDifferential`, and builds the corresponding
   probability-weighted refinement tower.
4. **Concrete `ℕ`-Indexed Witnesses on `Fin (k + 1)`**: Geometric
   positive-weight tower `geomWeightTower` and dyadic atom-splitting
   probability refinement tower `dyadicRefineTower` with explicit nontrivial
   separation and stabilization theorems.
-/

noncomputable section

open Finset
open scoped BigOperators

namespace InfoGeometry.Canonical.FiniteInformationStageColimit

open InfoGeometry.Canonical.DirectedDomainColimitProjections
open InfoGeometry.Canonical.FiniteFisherRaoSquareRoot
open InfoGeometry.Canonical.FiniteScalarLogLaplace

universe u v

/-! ## 1. Injective Positive-Weight Information Stages -/

/-- A finite carrier equipped with strictly positive reference weights. -/
structure PositiveWeightStage (ι : Type u) [Fintype ι] where
  weight : ι → ℝ
  weight_pos : ∀ i, 0 < weight i

namespace PositiveWeightStage

/-- View a `StrictProbability` vector as a `PositiveWeightStage`. -/
def ofStrictProbability {ι : Type u} [Fintype ι] (P : StrictProbability ι) :
    PositiveWeightStage ι where
  weight := P.probability
  weight_pos := P.probability_pos

/-- View an exponential-family Gibbs distribution at parameter `θ` as a
`PositiveWeightStage`. -/
def ofFamily {ι : Type u} [Fintype ι] [Nonempty ι]
    (F : FiniteScalarLogLaplace.Family ι) (θ : ℝ) :
    PositiveWeightStage ι where
  weight := F.probability θ
  weight_pos := F.probability_pos θ

end PositiveWeightStage

/-- Weighted Fisher-Rao bilinear pairing on a positive-weight stage. -/
def weightFisherPair {ι : Type u} [Fintype ι] (w : PositiveWeightStage ι)
    (h k : ι → ℝ) : ℝ :=
  ∑ i : ι, h i * k i / w.weight i

@[simp]
theorem weightFisherPair_ofStrictProbability {ι : Type u} [Fintype ι]
    (P : StrictProbability ι) (h k : ι → ℝ) :
    weightFisherPair (PositiveWeightStage.ofStrictProbability P) h k = P.fisherPair h k :=
  rfl

/-- Bilinear map packaging `weightFisherPair`. -/
def weightFisherBilin {ι : Type u} [Fintype ι] (w : PositiveWeightStage ι) :
    (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (weightFisherPair w)
    (fun h₁ h₂ k => by
      simp only [weightFisherPair, Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib])
    (fun r h k => by
      simp only [weightFisherPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)
    (fun h k₁ k₂ => by
      simp only [weightFisherPair, Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib])
    (fun r h k => by
      simp only [weightFisherPair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring)

@[simp]
theorem weightFisherBilin_apply {ι : Type u} [Fintype ι]
    (w : PositiveWeightStage ι) (h k : ι → ℝ) :
    weightFisherBilin w h k = weightFisherPair w h k :=
  rfl

theorem weightFisherPair_symm {ι : Type u} [Fintype ι]
    (w : PositiveWeightStage ι) (h k : ι → ℝ) :
    weightFisherPair w h k = weightFisherPair w k h := by
  unfold weightFisherPair
  refine Finset.sum_congr rfl fun i _ => by ring

theorem weightFisherPair_self_nonneg {ι : Type u} [Fintype ι]
    (w : PositiveWeightStage ι) (h : ι → ℝ) :
    0 ≤ weightFisherPair w h h :=
  Finset.sum_nonneg fun i _ => div_nonneg (mul_self_nonneg (h i)) (w.weight_pos i).le

theorem weightFisherPair_self_eq_zero_iff {ι : Type u} [Fintype ι]
    (w : PositiveWeightStage ι) (h : ι → ℝ) :
    weightFisherPair w h h = 0 ↔ h = 0 := by
  constructor
  · intro hzero
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), h i * h i / w.weight i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        div_nonneg (mul_self_nonneg (h i)) (w.weight_pos i).le).mp hzero
    ext i
    have hi := hterm i (Finset.mem_univ i)
    have hsq : h i * h i = 0 := (div_eq_zero_iff.mp hi).resolve_right (w.weight_pos i).ne'
    exact mul_self_eq_zero.mp hsq
  · intro hzero
    subst hzero
    simp [weightFisherPair]

theorem weightFisherPair_pos_of_ne_zero {ι : Type u} [Fintype ι]
    (w : PositiveWeightStage ι) {h : ι → ℝ} (hh : h ≠ 0) :
    0 < weightFisherPair w h h :=
  lt_of_le_of_ne (weightFisherPair_self_nonneg w h)
    (Ne.symm ((weightFisherPair_self_eq_zero_iff w h).not.mpr hh))

/-- Zero-extended tangent pushforward along an injective stage embedding `e : α ↪ β`. -/
def pushTangent {α : Type u} {β : Type v} [Fintype α] (e : α ↪ β) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun h b := by
    classical
    exact ∑ a : α, if e a = b then h a else 0
  map_add' h₁ h₂ := by
    classical
    ext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp
  map_smul' r h := by
    classical
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    split_ifs <;> simp

/-- Tangent coordinate restriction along an injective stage embedding `e : α ↪ β`. -/
def pullTangent {α : Type u} {β : Type v} (e : α ↪ β) :
    (β → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun h a := h (e a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem pushTangent_apply_eq {α : Type u} {β : Type v} [Fintype α]
    (e : α ↪ β) (h : α → ℝ) (a : α) :
    pushTangent e h (e a) = h a := by
  classical
  change (∑ a' : α, if e a' = e a then h a' else 0) = h a
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ hne
    simp [e.injective.ne hne]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

@[simp]
theorem pullTangent_apply {α : Type u} {β : Type v} (e : α ↪ β)
    (h : β → ℝ) (a : α) :
    pullTangent e h a = h (e a) :=
  rfl

@[simp]
theorem pullTangent_comp_pushTangent {α : Type u} {β : Type v} [Fintype α]
    (e : α ↪ β) :
    (pullTangent e).comp (pushTangent e) = LinearMap.id := by
  ext h a
  exact pushTangent_apply_eq e h a

theorem pushTangent_injective {α : Type u} {β : Type v} [Fintype α]
    (e : α ↪ β) :
    Function.Injective (pushTangent e) := by
  intro h₁ h₂ heq
  have hret := congrArg (pullTangent e) heq
  have h1 := LinearMap.congr_fun (pullTangent_comp_pushTangent e) h₁
  have h2 := LinearMap.congr_fun (pullTangent_comp_pushTangent e) h₂
  exact h1.symm.trans (hret.trans h2)

theorem sum_mul_pushTangent {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (e : α ↪ β) (g : β → ℝ) (h : α → ℝ) :
    ∑ b : β, g b * pushTangent e h b = ∑ a : α, g (e a) * h a := by
  classical
  calc
    (∑ b : β, g b * pushTangent e h b)
        = ∑ b : β, ∑ a : α, if e a = b then g b * h a else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            change g b * (∑ a : α, if e a = b then h a else 0) = _
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            split_ifs <;> simp
    _ = ∑ a : α, ∑ b : β, if e a = b then g b * h a else 0 := Finset.sum_comm
    _ = ∑ a : α, g (e a) * h a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single (e a)]
          · simp
          · intro b _ hne
            simp [Ne.symm hne]
          · intro hb
            exact absurd (Finset.mem_univ (e a)) hb

/-- Exact Fisher-Rao isometry of `pushTangent` when weights agree on the image of `e`. -/
theorem weightFisherPair_pushTangent_eq {α : Type u} {β : Type v}
    [Fintype α] [Fintype β]
    (w : PositiveWeightStage α) (w' : PositiveWeightStage β) (e : α ↪ β)
    (hw : ∀ a, w'.weight (e a) = w.weight a) (h k : α → ℝ) :
    weightFisherPair w' (pushTangent e h) (pushTangent e k) = weightFisherPair w h k := by
  calc
    weightFisherPair w' (pushTangent e h) (pushTangent e k)
        = ∑ b : β, (pushTangent e k b / w'.weight b) * pushTangent e h b := by
            refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a : α, (pushTangent e k (e a) / w'.weight (e a)) * h a :=
          sum_mul_pushTangent e (fun b => pushTangent e k b / w'.weight b) h
    _ = ∑ a : α, h a * k a / w.weight a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [pushTangent_apply_eq, hw a]
          ring

/-- Fisher-Rao contraction inequality under `pullTangent`. -/
theorem weightFisherPair_pullTangent_le {α : Type u} {β : Type v}
    [Fintype α] [Fintype β]
    (w : PositiveWeightStage α) (w' : PositiveWeightStage β) (e : α ↪ β)
    (hw : ∀ a, w'.weight (e a) = w.weight a) (h : β → ℝ) :
    weightFisherPair w (pullTangent e h) (pullTangent e h) ≤ weightFisherPair w' h h := by
  calc
    weightFisherPair w (pullTangent e h) (pullTangent e h)
        = ∑ a : α, h (e a) * h (e a) / w'.weight (e a) := by
            refine Finset.sum_congr rfl fun a _ => by simp [pullTangent, hw a]
    _ = ∑ b ∈ Finset.univ.map e, h b * h b / w'.weight b :=
          (Finset.sum_map Finset.univ e (fun b => h b * h b / w'.weight b)).symm
    _ ≤ ∑ b : β, h b * h b / w'.weight b :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
            div_nonneg (mul_self_nonneg (h b)) (w'.weight_pos b).le

/-! ## 2. Filtered Colimit of Information Stages and Fisher Stabilization -/

/-- A sequential tower of positive-weight finite information stages with
weight-preserving injective transitions `embed n : ι n ↪ ι (n + 1)`. -/
structure PositiveWeightTower where
  ι : ℕ → Type u
  [fintype : ∀ n, Fintype (ι n)]
  stage : ∀ n, PositiveWeightStage (ι n)
  embed : ∀ n, ι n ↪ ι (n + 1)
  weight_embed : ∀ n a, (stage (n + 1)).weight (embed n a) = (stage n).weight a

attribute [instance] PositiveWeightTower.fintype

/-- Package a `PositiveWeightTower` as a `DirectedRetractTower` from
`DirectedDomainColimitProjections`. -/
def PositiveWeightTower.toDirectedRetractTower (T : PositiveWeightTower.{u}) :
    DirectedRetractTower ℝ (fun n => T.ι n → ℝ) where
  iota n := pushTangent (T.embed n)
  retract n := pullTangent (T.embed n)
  retract_comp_iota n := pullTangent_comp_pushTangent (T.embed n)

/-- Filtered inductive colimit of the tangent spaces of a `PositiveWeightTower`. -/
abbrev InfoTangentColimit (T : PositiveWeightTower.{u}) : Type u :=
  DomainColimit T.toDirectedRetractTower

theorem infoStageIncl_injective (T : PositiveWeightTower.{u}) (k : ℕ) :
    Function.Injective (stageIncl T.toDirectedRetractTower k) :=
  stageIncl_injective T.toDirectedRetractTower k

theorem towerIncl_weightFisherPair (T : PositiveWeightTower.{u}) {i j : ℕ} (h : i ≤ j)
    (x y : T.ι i → ℝ) :
    weightFisherPair (T.stage j)
        (towerIncl T.toDirectedRetractTower h x)
        (towerIncl T.toDirectedRetractTower h y) =
      weightFisherPair (T.stage i) x y := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      simp
    · have h' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne h hij)
      rw [towerIncl_succ_right T.toDirectedRetractTower h']
      simp only [LinearMap.comp_apply]
      change weightFisherPair (T.stage (j + 1))
          (pushTangent (T.embed j) (towerIncl T.toDirectedRetractTower h' x))
          (pushTangent (T.embed j) (towerIncl T.toDirectedRetractTower h' y)) =
        weightFisherPair (T.stage i) x y
      rw [weightFisherPair_pushTangent_eq (T.stage j) (T.stage (j + 1))
        (T.embed j) (T.weight_embed j)]
      exact ih h'

theorem towerRetract_weightFisherPair_le (T : PositiveWeightTower.{u}) {i j : ℕ}
    (h : i ≤ j) (x : T.ι j → ℝ) :
    weightFisherPair (T.stage i)
        (towerRetract T.toDirectedRetractTower h x)
        (towerRetract T.toDirectedRetractTower h x) ≤
      weightFisherPair (T.stage j) x x := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      simp
    · have h' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne h hij)
      rw [towerRetract_succ_right T.toDirectedRetractTower h']
      simp only [LinearMap.comp_apply]
      refine le_trans (ih h' (T.toDirectedRetractTower.retract j x)) ?_
      exact weightFisherPair_pullTangent_le (T.stage j) (T.stage (j + 1))
        (T.embed j) (T.weight_embed j) x

private theorem stagePair_upper_eq (T : PositiveWeightTower.{u})
    {i j k₁ k₂ : ℕ} (hi₁ : i ≤ k₁) (hj₁ : j ≤ k₁) (hi₂ : i ≤ k₂) (hj₂ : j ≤ k₂)
    (x : T.ι i → ℝ) (y : T.ι j → ℝ) :
    weightFisherPair (T.stage k₁)
        (towerIncl T.toDirectedRetractTower hi₁ x)
        (towerIncl T.toDirectedRetractTower hj₁ y) =
      weightFisherPair (T.stage k₂)
        (towerIncl T.toDirectedRetractTower hi₂ x)
        (towerIncl T.toDirectedRetractTower hj₂ y) := by
  let m := max k₁ k₂
  have hk₁ : k₁ ≤ m := le_max_left k₁ k₂
  have hk₂ : k₂ ≤ m := le_max_right k₁ k₂
  rw [← towerIncl_weightFisherPair T hk₁, ← towerIncl_weightFisherPair T hk₂]
  have hx : towerIncl T.toDirectedRetractTower hk₁ (towerIncl T.toDirectedRetractTower hi₁ x) =
      towerIncl T.toDirectedRetractTower hk₂ (towerIncl T.toDirectedRetractTower hi₂ x) := by
    have h1 := LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hi₁ hk₁) x
    have h2 := LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hi₂ hk₂) x
    exact h1.trans h2.symm
  have hy : towerIncl T.toDirectedRetractTower hk₁ (towerIncl T.toDirectedRetractTower hj₁ y) =
      towerIncl T.toDirectedRetractTower hk₂ (towerIncl T.toDirectedRetractTower hj₂ y) := by
    have h1 := LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hj₁ hk₁) y
    have h2 := LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hj₂ hk₂) y
    exact h1.trans h2.symm
  rw [hx, hy]

private def stageRightCocone (T : PositiveWeightTower.{u}) (i : ℕ)
    (x : T.ι i → ℝ) (j : ℕ) : (T.ι j → ℝ) →ₗ[ℝ] ℝ :=
  ((weightFisherBilin (T.stage (max i j)))
    (towerIncl T.toDirectedRetractTower (le_max_left i j) x)).comp
    (towerIncl T.toDirectedRetractTower (le_max_right i j))

private theorem stageRightCocone_compat (T : PositiveWeightTower.{u})
    (i : ℕ) (x : T.ι i → ℝ) (j₁ j₂ : ℕ) (hjj : j₁ ≤ j₂) (y : T.ι j₁ → ℝ) :
    stageRightCocone T i x j₂ (towerIncl T.toDirectedRetractTower hjj y) =
      stageRightCocone T i x j₁ y := by
  simp only [stageRightCocone, LinearMap.comp_apply, weightFisherBilin_apply]
  have hcomp :
      towerIncl T.toDirectedRetractTower (le_max_right i j₂)
          (towerIncl T.toDirectedRetractTower hjj y) =
        towerIncl T.toDirectedRetractTower (le_trans hjj (le_max_right i j₂)) y :=
    LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hjj (le_max_right i j₂)) y
  rw [hcomp]
  exact stagePair_upper_eq T (le_max_left i j₂) (le_trans hjj (le_max_right i j₂))
    (le_max_left i j₁) (le_max_right i j₁) x y

private def colimitFisherRight (T : PositiveWeightTower.{u}) (i : ℕ)
    (x : T.ι i → ℝ) : InfoTangentColimit T →ₗ[ℝ] ℝ :=
  Module.DirectLimit.lift ℝ ℕ (fun n => T.ι n → ℝ)
    (fun _ _ h => towerIncl T.toDirectedRetractTower h)
    (stageRightCocone T i x) (stageRightCocone_compat T i x)

private theorem colimitFisherRight_stage (T : PositiveWeightTower.{u}) (i j : ℕ)
    (x : T.ι i → ℝ) (y : T.ι j → ℝ) :
    colimitFisherRight T i x (stageIncl T.toDirectedRetractTower j y) =
      weightFisherPair (T.stage (max i j))
        (towerIncl T.toDirectedRetractTower (le_max_left i j) x)
        (towerIncl T.toDirectedRetractTower (le_max_right i j) y) := by
  unfold colimitFisherRight stageIncl
  rw [Module.DirectLimit.lift_of]
  rfl

private def colimitFisherLeftCocone (T : PositiveWeightTower.{u}) (i : ℕ) :
    (T.ι i → ℝ) →ₗ[ℝ] (InfoTangentColimit T →ₗ[ℝ] ℝ) where
  toFun := colimitFisherRight T i
  map_add' x₁ x₂ := by
    let : DirectedSystem (fun n => T.ι n → ℝ)
        (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
      directedSystem T.toDirectedRetractTower
    apply LinearMap.ext
    intro z
    refine Module.DirectLimit.induction_on z ?_
    intro j y
    change colimitFisherRight T i (x₁ + x₂) (stageIncl T.toDirectedRetractTower j y) =
      colimitFisherRight T i x₁ (stageIncl T.toDirectedRetractTower j y) +
      colimitFisherRight T i x₂ (stageIncl T.toDirectedRetractTower j y)
    simp only [colimitFisherRight_stage, map_add, ← weightFisherBilin_apply, LinearMap.add_apply]
  map_smul' r x := by
    let : DirectedSystem (fun n => T.ι n → ℝ)
        (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
      directedSystem T.toDirectedRetractTower
    apply LinearMap.ext
    intro z
    refine Module.DirectLimit.induction_on z ?_
    intro j y
    change colimitFisherRight T i (r • x) (stageIncl T.toDirectedRetractTower j y) =
      r • colimitFisherRight T i x (stageIncl T.toDirectedRetractTower j y)
    simp only [colimitFisherRight_stage, map_smul, ← weightFisherBilin_apply, LinearMap.smul_apply]

private theorem colimitFisherLeftCocone_compat (T : PositiveWeightTower.{u})
    (i₁ i₂ : ℕ) (hii : i₁ ≤ i₂) (x : T.ι i₁ → ℝ) :
    colimitFisherLeftCocone T i₂ (towerIncl T.toDirectedRetractTower hii x) =
      colimitFisherLeftCocone T i₁ x := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  apply LinearMap.ext
  intro z
  refine Module.DirectLimit.induction_on z ?_
  intro j y
  change colimitFisherRight T i₂ (towerIncl T.toDirectedRetractTower hii x)
      (stageIncl T.toDirectedRetractTower j y) =
    colimitFisherRight T i₁ x (stageIncl T.toDirectedRetractTower j y)
  simp only [colimitFisherRight_stage]
  have hcomp :
      towerIncl T.toDirectedRetractTower (le_max_left i₂ j)
          (towerIncl T.toDirectedRetractTower hii x) =
        towerIncl T.toDirectedRetractTower (le_trans hii (le_max_left i₂ j)) x :=
    LinearMap.congr_fun (towerIncl_trans T.toDirectedRetractTower hii (le_max_left i₂ j)) x
  rw [hcomp]
  exact stagePair_upper_eq T (le_trans hii (le_max_left i₂ j)) (le_max_right i₂ j)
    (le_max_left i₁ j) (le_max_right i₁ j) x y

/-- Lifted Fisher-Rao bilinear form on the filtered colimit `InfoTangentColimit T`. -/
def colimitFisherPair (T : PositiveWeightTower.{u}) :
    InfoTangentColimit T →ₗ[ℝ] InfoTangentColimit T →ₗ[ℝ] ℝ :=
  Module.DirectLimit.lift ℝ ℕ (fun n => T.ι n → ℝ)
    (fun _ _ h => towerIncl T.toDirectedRetractTower h)
    (colimitFisherLeftCocone T) (colimitFisherLeftCocone_compat T)

theorem colimitFisherPair_stage_stage (T : PositiveWeightTower.{u}) (i j : ℕ)
    (x : T.ι i → ℝ) (y : T.ι j → ℝ) :
    colimitFisherPair T (stageIncl T.toDirectedRetractTower i x)
        (stageIncl T.toDirectedRetractTower j y) =
      weightFisherPair (T.stage (max i j))
        (towerIncl T.toDirectedRetractTower (le_max_left i j) x)
        (towerIncl T.toDirectedRetractTower (le_max_right i j) y) := by
  unfold colimitFisherPair stageIncl
  rw [Module.DirectLimit.lift_of]
  exact colimitFisherRight_stage T i j x y

/-- Same-stage readback of `colimitFisherPair` recovers `weightFisherPair` exactly. -/
@[simp]
theorem colimitFisherPair_stage (T : PositiveWeightTower.{u}) (k : ℕ)
    (x y : T.ι k → ℝ) :
    colimitFisherPair T (stageIncl T.toDirectedRetractTower k x)
        (stageIncl T.toDirectedRetractTower k y) =
      weightFisherPair (T.stage k) x y := by
  rw [colimitFisherPair_stage_stage]
  exact towerIncl_weightFisherPair T (le_max_left k k) x y

theorem colimitFisherPair_symm (T : PositiveWeightTower.{u})
    (z w : InfoTangentColimit T) :
    colimitFisherPair T z w = colimitFisherPair T w z := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  obtain ⟨k, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ z w
  change colimitFisherPair T (stageIncl T.toDirectedRetractTower k x)
      (stageIncl T.toDirectedRetractTower k y) =
    colimitFisherPair T (stageIncl T.toDirectedRetractTower k y)
      (stageIncl T.toDirectedRetractTower k x)
  simp only [colimitFisherPair_stage]
  exact weightFisherPair_symm (T.stage k) x y

theorem colimitFisherPair_self_nonneg (T : PositiveWeightTower.{u})
    (z : InfoTangentColimit T) :
    0 ≤ colimitFisherPair T z z := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  obtain ⟨k, x, rfl⟩ := Module.DirectLimit.exists_of z
  change 0 ≤ colimitFisherPair T (stageIncl T.toDirectedRetractTower k x)
      (stageIncl T.toDirectedRetractTower k x)
  rw [colimitFisherPair_stage]
  exact weightFisherPair_self_nonneg (T.stage k) x

theorem colimitFisherPair_pos_of_ne_zero (T : PositiveWeightTower.{u})
    {z : InfoTangentColimit T} (hz : z ≠ 0) :
    0 < colimitFisherPair T z z := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  obtain ⟨k, x, rfl⟩ := Module.DirectLimit.exists_of z
  have hx : x ≠ 0 := by
    intro h0
    subst h0
    exact hz (map_zero _)
  change 0 < colimitFisherPair T (stageIncl T.toDirectedRetractTower k x)
      (stageIncl T.toDirectedRetractTower k x)
  rw [colimitFisherPair_stage]
  exact weightFisherPair_pos_of_ne_zero (T.stage k) hx

/-- Monotonicity under colimit-to-stage projections: projecting a colimit tangent
vector back to finite stage `k` never increases its Fisher-Rao norm. -/
theorem colimitInfoProj_fisher_le (T : PositiveWeightTower.{u}) (k : ℕ)
    (z : InfoTangentColimit T) :
    weightFisherPair (T.stage k)
        (colimitProj T.toDirectedRetractTower k z)
        (colimitProj T.toDirectedRetractTower k z) ≤
      colimitFisherPair T z z := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of z
  change weightFisherPair (T.stage k)
      (colimitProj T.toDirectedRetractTower k (stageIncl T.toDirectedRetractTower m x))
      (colimitProj T.toDirectedRetractTower k (stageIncl T.toDirectedRetractTower m x)) ≤
    colimitFisherPair T (stageIncl T.toDirectedRetractTower m x)
      (stageIncl T.toDirectedRetractTower m x)
  rw [colimitFisherPair_stage]
  by_cases hkm : k ≤ m
  · rw [colimitProj_stageIncl_of_le T.toDirectedRetractTower hkm x]
    exact towerRetract_weightFisherPair_le T hkm x
  · have hmk : m ≤ k := le_of_not_ge hkm
    rw [colimitProj_stageIncl_of_le' T.toDirectedRetractTower hmk x,
      towerIncl_weightFisherPair T hmk]

/-- Finite-stage Fisher stabilization: for every `z : InfoTangentColimit T`, the
projected stage Fisher-Rao norm equals the colimit Fisher-Rao norm for all
sufficiently high stages `k ≥ k₀`. -/
theorem colimitInfoProj_fisher_stabilizes (T : PositiveWeightTower.{u})
    (z : InfoTangentColimit T) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      weightFisherPair (T.stage k)
          (colimitProj T.toDirectedRetractTower k z)
          (colimitProj T.toDirectedRetractTower k z) =
        colimitFisherPair T z z := by
  let : DirectedSystem (fun n => T.ι n → ℝ)
      (fun _ _ h => towerIncl T.toDirectedRetractTower h) :=
    directedSystem T.toDirectedRetractTower
  obtain ⟨k₀, x, rfl⟩ := Module.DirectLimit.exists_of z
  refine ⟨k₀, fun k hk => ?_⟩
  change weightFisherPair (T.stage k)
      (colimitProj T.toDirectedRetractTower k (stageIncl T.toDirectedRetractTower k₀ x))
      (colimitProj T.toDirectedRetractTower k (stageIncl T.toDirectedRetractTower k₀ x)) =
    colimitFisherPair T (stageIncl T.toDirectedRetractTower k₀ x)
      (stageIncl T.toDirectedRetractTower k₀ x)
  rw [colimitProj_stageIncl_of_le' T.toDirectedRetractTower hk x,
    towerIncl_weightFisherPair T hk, colimitFisherPair_stage]

/-! ## 3. Normalized `StrictProbability` Refinement & Coarse-Graining -/

section ProbabilityRefinement

/-- Score pullback along a coarse-graining surjection `π : β → α`. -/
def scorePullback {α : Type u} {β : Type v} (π : β → α) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun f b := f (π b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem scorePullback_apply {α : Type u} {β : Type v} (π : β → α)
    (f : α → ℝ) (b : β) :
    scorePullback π f b = f (π b) :=
  rfl

/-- `scorePullback π` is injective whenever `π` admits a section `s : α ↪ β`. -/
theorem scorePullback_injective {α : Type u} {β : Type v} (π : β → α)
    (s : α ↪ β) (hs : ∀ a, π (s a) = a) :
    Function.Injective (scorePullback π) := by
  intro f g hfg
  ext a
  have h := congrFun hfg (s a)
  simpa [scorePullback, hs a] using h

/-- Expectation of a real observable under a `StrictProbability` distribution. -/
def probExpectation {ι : Type u} [Fintype ι] (P : StrictProbability ι)
    (f : ι → ℝ) : ℝ :=
  ∑ i : ι, P.probability i * f i

/-- Second-moment / Fisher-score inner product under a `StrictProbability` distribution. -/
def scoreInner {ι : Type u} [Fintype ι] (P : StrictProbability ι)
    (f g : ι → ℝ) : ℝ :=
  ∑ i : ι, P.probability i * f i * g i

/-- Variance of a real observable under a `StrictProbability` distribution. -/
def probVariance {ι : Type u} [Fintype ι] (P : StrictProbability ι)
    (f : ι → ℝ) : ℝ :=
  ∑ i : ι, P.probability i * (f i - probExpectation P f) ^ 2

theorem sum_fine_mul_pullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (g : α → ℝ) :
    ∑ b : β, P_fine.probability b * g (π b) = ∑ a : α, P_coarse.probability a * g a := by
  calc
    (∑ b : β, P_fine.probability b * g (π b))
        = ∑ a : α, ∑ b ∈ Finset.univ.filter (fun b => π b = a),
            P_fine.probability b * g (π b) := by
          symm
          exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := π) (h := fun _ _ => Finset.mem_univ _)
            (f := fun b => P_fine.probability b * g (π b))
    _ = ∑ a : α, (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b) * g a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [(Finset.mem_filter.mp hb).2]
    _ = ∑ a : α, P_coarse.probability a * g a := by
          refine Finset.sum_congr rfl fun a _ => by rw [hcompat a]

/-- `scorePullback π` preserves expectation under fiber-sum compatibility. -/
theorem probExpectation_scorePullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (f : α → ℝ) :
    probExpectation P_fine (scorePullback π f) = probExpectation P_coarse f :=
  sum_fine_mul_pullback P_coarse P_fine π hcompat f

/-- `scorePullback π` preserves the Fisher-score inner product. -/
theorem scoreInner_scorePullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (f g : α → ℝ) :
    scoreInner P_fine (scorePullback π f) (scorePullback π g) = scoreInner P_coarse f g := by
  simpa [scoreInner, mul_assoc] using
    sum_fine_mul_pullback P_coarse P_fine π hcompat (fun a => f a * g a)

/-- `scorePullback π` preserves variance under fiber-sum compatibility. -/
theorem probVariance_scorePullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (f : α → ℝ) :
    probVariance P_fine (scorePullback π f) = probVariance P_coarse f := by
  unfold probVariance
  rw [probExpectation_scorePullback P_coarse P_fine π hcompat f]
  exact sum_fine_mul_pullback P_coarse P_fine π hcompat
    (fun a => (f a - probExpectation P_coarse f) ^ 2)

/-- `scorePullback π` preserves the Fisher-Rao pairing of probability-weighted
score tangent vectors. -/
theorem fisherPair_scoreTangent_scorePullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (f g : α → ℝ) :
    P_fine.fisherPair
        (fun b => P_fine.probability b * scorePullback π f b)
        (fun b => P_fine.probability b * scorePullback π g b) =
      P_coarse.fisherPair
        (fun a => P_coarse.probability a * f a)
        (fun a => P_coarse.probability a * g a) := by
  have hfine :
      P_fine.fisherPair
          (fun b => P_fine.probability b * scorePullback π f b)
          (fun b => P_fine.probability b * scorePullback π g b) =
        scoreInner P_fine (scorePullback π f) (scorePullback π g) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    have hb : P_fine.probability b ≠ 0 := (P_fine.probability_pos b).ne'
    field_simp [hb]
  have hcoarse :
      P_coarse.fisherPair
          (fun a => P_coarse.probability a * f a)
          (fun a => P_coarse.probability a * g a) =
        scoreInner P_coarse f g := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha : P_coarse.probability a ≠ 0 := (P_coarse.probability_pos a).ne'
    field_simp [ha]
  rw [hfine, hcoarse]
  exact scoreInner_scorePullback P_coarse P_fine π hcompat f g

/-- Coarse-graining pushforward of tangent vectors by summing over `π`-fibers. -/
def fiberSum {α : Type u} {β : Type v} [Fintype β] [DecidableEq α] (π : β → α) :
    (β → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun h a := ∑ b ∈ Finset.univ.filter (fun b => π b = a), h b
  map_add' h₁ h₂ := by
    ext a
    simp [Finset.sum_add_distrib]
  map_smul' r h := by
    ext a
    simp [Finset.mul_sum]

@[simp]
theorem fiberSum_apply {α : Type u} {β : Type v} [Fintype β] [DecidableEq α]
    (π : β → α) (h : β → ℝ) (a : α) :
    fiberSum π h a = ∑ b ∈ Finset.univ.filter (fun b => π b = a), h b :=
  rfl

theorem sum_fiberSum {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α]
    (π : β → α) (h : β → ℝ) :
    ∑ a : α, fiberSum π h a = ∑ b : β, h b :=
  Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := π) (h := fun _ _ => Finset.mem_univ _) (f := h)

/-- `fiberSum π` preserves the affine probability-simplex tangent hyperplane. -/
def fiberSumTangent {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (h : P_fine.Tangent) : P_coarse.Tangent :=
  ⟨fiberSum π h.1, by rw [sum_fiberSum, h.2]⟩

/-- Coarse-graining Cauchy–Schwarz Fisher-Rao contraction:
`P_coarse.fisherPair (fiberSum π h) (fiberSum π h) ≤ P_fine.fisherPair h h`. -/
theorem fisherPair_fiberSum_le {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (h : β → ℝ) :
    P_coarse.fisherPair (fiberSum π h) (fiberSum π h) ≤ P_fine.fisherPair h h := by
  have hfiber : ∀ a : α,
      fiberSum π h a * fiberSum π h a / P_coarse.probability a ≤
        ∑ b ∈ Finset.univ.filter (fun b => π b = a), h b * h b / P_fine.probability b := by
    intro a
    let S := Finset.univ.filter (fun b => π b = a)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
      (fun b => Real.sqrt (P_fine.probability b))
      (fun b => P_fine.twoSqrtDifferential h b)
    have hnum :
        (∑ b ∈ S, Real.sqrt (P_fine.probability b) * P_fine.twoSqrtDifferential h b) =
          fiberSum π h a := by
      change (∑ b ∈ S, Real.sqrt (P_fine.probability b) *
          (h b / Real.sqrt (P_fine.probability b))) = ∑ b ∈ S, h b
      refine Finset.sum_congr rfl fun b _ => ?_
      have hsqrt : Real.sqrt (P_fine.probability b) ≠ 0 :=
        (Real.sqrt_ne_zero').2 (P_fine.probability_pos b)
      field_simp [hsqrt]
    have hleft : (∑ b ∈ S, (Real.sqrt (P_fine.probability b)) ^ 2) =
        P_coarse.probability a := by
      calc
        (∑ b ∈ S, (Real.sqrt (P_fine.probability b)) ^ 2)
            = ∑ b ∈ S, P_fine.probability b := by
                refine Finset.sum_congr rfl fun b _ =>
                  Real.sq_sqrt (P_fine.probability_pos b).le
        _ = P_coarse.probability a := hcompat a
    have hright : (∑ b ∈ S, (P_fine.twoSqrtDifferential h b) ^ 2) =
        ∑ b ∈ S, h b * h b / P_fine.probability b := by
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [StrictProbability.twoSqrtDifferential_apply, div_pow,
        Real.sq_sqrt (P_fine.probability_pos b).le, pow_two]
    rw [hnum, hleft, hright] at hcs
    rw [div_le_iff₀ (P_coarse.probability_pos a)]
    simpa [pow_two, mul_comm] using hcs
  calc
    P_coarse.fisherPair (fiberSum π h) (fiberSum π h)
        = ∑ a : α, fiberSum π h a * fiberSum π h a / P_coarse.probability a := rfl
    _ ≤ ∑ a : α, ∑ b ∈ Finset.univ.filter (fun b => π b = a),
          h b * h b / P_fine.probability b := Finset.sum_le_sum fun a _ => hfiber a
    _ = ∑ b : β, h b * h b / P_fine.probability b :=
          Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
            (g := π) (h := fun _ _ => Finset.mem_univ _)
            (f := fun b => h b * h b / P_fine.probability b)
    _ = P_fine.fisherPair h h := rfl

/-- Equivalent contraction in `StrictProbability.twoSqrtDifferential` Euclidean
coordinates from `FiniteFisherRaoSquareRoot.lean`. -/
theorem euclideanPair_twoSqrtDifferential_fiberSum_le {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (h : β → ℝ) :
    P_coarse.euclideanPair (P_coarse.twoSqrtDifferential (fiberSum π h))
        (P_coarse.twoSqrtDifferential (fiberSum π h)) ≤
      P_fine.euclideanPair (P_fine.twoSqrtDifferential h)
        (P_fine.twoSqrtDifferential h) := by
  rw [P_coarse.euclideanPair_twoSqrtDifferential, P_fine.euclideanPair_twoSqrtDifferential]
  exact fisherPair_fiberSum_le P_coarse P_fine π hcompat h

/-- Conditional expectation retraction of observables along `π : β → α`,
left inverse to `scorePullback π`. -/
def condExp {α : Type u} {β : Type v} [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α) :
    (β → ℝ) →ₗ[ℝ] (α → ℝ) where
  toFun g a :=
    (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * g b) /
      P_coarse.probability a
  map_add' g₁ g₂ := by
    ext a
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r g := by
    ext a
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul :
        (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * (r * g b)) =
          r * ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * g b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hmul, mul_div_assoc]

@[simp]
theorem condExp_comp_scorePullback {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a) :
    (condExp P_coarse P_fine π).comp (scorePullback π) = LinearMap.id := by
  apply LinearMap.ext
  intro f
  funext a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, condExp, LinearMap.coe_mk,
    AddHom.coe_mk, scorePullback_apply]
  have hsum :
      (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * f (π b)) =
        P_coarse.probability a * f a := by
    calc
      (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * f (π b))
          = ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b * f a := by
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [(Finset.mem_filter.mp hb).2]
      _ = (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b) * f a := by
            rw [← Finset.sum_mul]
      _ = P_coarse.probability a * f a := by rw [hcompat a]
  rw [hsum]
  exact mul_div_cancel_left₀ (f a) (P_coarse.probability_pos a).ne'

/-- Probability-weighted tangent lift along a coarse-graining `π : β → α`,
right inverse to `fiberSum π` and isometric for the Fisher-Rao pairing. -/
def probWeightedPush {α : Type u} {β : Type v} [Fintype α] [Fintype β]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α) :
    (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun h b := (P_fine.probability b / P_coarse.probability (π b)) * h (π b)
  map_add' h₁ h₂ := by
    ext b
    simp [mul_add]
  map_smul' r h := by
    ext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

@[simp]
theorem fiberSum_comp_probWeightedPush {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a) :
    (fiberSum π).comp (probWeightedPush P_coarse P_fine π) = LinearMap.id := by
  apply LinearMap.ext
  intro h
  funext a
  simp only [LinearMap.comp_apply, LinearMap.id_apply, fiberSum_apply, probWeightedPush,
    LinearMap.coe_mk, AddHom.coe_mk]
  calc
    (∑ b ∈ Finset.univ.filter (fun b => π b = a),
        (P_fine.probability b / P_coarse.probability (π b)) * h (π b))
        = ∑ b ∈ Finset.univ.filter (fun b => π b = a),
            P_fine.probability b * (h a / P_coarse.probability a) := by
            refine Finset.sum_congr rfl fun b hb => ?_
            rw [(Finset.mem_filter.mp hb).2]
            ring
    _ = (∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b) *
          (h a / P_coarse.probability a) := by
          rw [← Finset.sum_mul]
    _ = P_coarse.probability a * (h a / P_coarse.probability a) := by rw [hcompat a]
    _ = h a := mul_div_cancel₀ (h a) (P_coarse.probability_pos a).ne'

theorem probWeightedPush_injective {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a) :
    Function.Injective (probWeightedPush P_coarse P_fine π) := by
  intro h₁ h₂ heq
  have hret := congrArg (fiberSum π) heq
  have h1 := LinearMap.congr_fun (fiberSum_comp_probWeightedPush P_coarse P_fine π hcompat) h₁
  have h2 := LinearMap.congr_fun (fiberSum_comp_probWeightedPush P_coarse P_fine π hcompat) h₂
  exact h1.symm.trans (hret.trans h2)

/-- Exact Fisher-Rao isometry of `probWeightedPush`. -/
theorem fisherPair_probWeightedPush_eq {α : Type u} {β : Type v}
    [Fintype α] [Fintype β] [DecidableEq α]
    (P_coarse : StrictProbability α) (P_fine : StrictProbability β) (π : β → α)
    (hcompat : ∀ a : α,
      ∑ b ∈ Finset.univ.filter (fun b => π b = a), P_fine.probability b =
        P_coarse.probability a)
    (h k : α → ℝ) :
    P_fine.fisherPair
        (probWeightedPush P_coarse P_fine π h)
        (probWeightedPush P_coarse P_fine π k) =
      P_coarse.fisherPair h k := by
  have hpoint :
      P_fine.fisherPair
          (probWeightedPush P_coarse P_fine π h)
          (probWeightedPush P_coarse P_fine π k) =
        ∑ b : β, P_fine.probability b *
          ((h (π b) * k (π b)) / (P_coarse.probability (π b)) ^ 2) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [probWeightedPush, LinearMap.coe_mk, AddHom.coe_mk]
    have hb : P_fine.probability b ≠ 0 := (P_fine.probability_pos b).ne'
    have ha : P_coarse.probability (π b) ≠ 0 := (P_coarse.probability_pos (π b)).ne'
    field_simp [hb, ha]
  rw [hpoint, sum_fine_mul_pullback P_coarse P_fine π hcompat
    (fun a => (h a * k a) / (P_coarse.probability a) ^ 2)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : P_coarse.probability a ≠ 0 := (P_coarse.probability_pos a).ne'
  field_simp [ha]

/-- Sequential refinement tower of normalized `StrictProbability` stages with
coarse-graining surjections `proj n`, injective sections `sec n`, and
fiber-sum compatibility. -/
structure StrictProbabilityRefinementTower where
  ι : ℕ → Type u
  [fintype : ∀ n, Fintype (ι n)]
  [deceq : ∀ n, DecidableEq (ι n)]
  prob : ∀ n, StrictProbability (ι n)
  proj : ∀ n, ι (n + 1) → ι n
  sec : ∀ n, ι n ↪ ι (n + 1)
  proj_sec : ∀ n a, proj n (sec n a) = a
  fiber_compat : ∀ n (a : ι n),
    ∑ b ∈ Finset.univ.filter (fun b => proj n b = a), (prob (n + 1)).probability b =
      (prob n).probability a

attribute [instance] StrictProbabilityRefinementTower.fintype
attribute [instance] StrictProbabilityRefinementTower.deceq

/-- Directed score-observable retract tower `(scorePullback, condExp)` associated
to a `StrictProbabilityRefinementTower`. -/
def StrictProbabilityRefinementTower.scoreTower
    (R : StrictProbabilityRefinementTower.{u}) :
    DirectedRetractTower ℝ (fun n => R.ι n → ℝ) where
  iota n := scorePullback (R.proj n)
  retract n := condExp (R.prob n) (R.prob (n + 1)) (R.proj n)
  retract_comp_iota n :=
    condExp_comp_scorePullback (R.prob n) (R.prob (n + 1)) (R.proj n) (R.fiber_compat n)

/-- Directed tangent retract tower `(probWeightedPush, fiberSum)` associated to a
`StrictProbabilityRefinementTower`. -/
def StrictProbabilityRefinementTower.tangentTower
    (R : StrictProbabilityRefinementTower.{u}) :
    DirectedRetractTower ℝ (fun n => R.ι n → ℝ) where
  iota n := probWeightedPush (R.prob n) (R.prob (n + 1)) (R.proj n)
  retract n := fiberSum (R.proj n)
  retract_comp_iota n :=
    fiberSum_comp_probWeightedPush (R.prob n) (R.prob (n + 1)) (R.proj n) (R.fiber_compat n)

theorem StrictProbabilityRefinementTower.scoreIncl_injective
    (R : StrictProbabilityRefinementTower.{u}) (k : ℕ) :
    Function.Injective (stageIncl R.scoreTower k) :=
  stageIncl_injective R.scoreTower k

theorem StrictProbabilityRefinementTower.tangentIncl_injective
    (R : StrictProbabilityRefinementTower.{u}) (k : ℕ) :
    Function.Injective (stageIncl R.tangentTower k) :=
  stageIncl_injective R.tangentTower k

theorem StrictProbabilityRefinementTower.towerIncl_fisherPair
    (R : StrictProbabilityRefinementTower.{u}) {i j : ℕ} (h : i ≤ j)
    (x y : R.ι i → ℝ) :
    (R.prob j).fisherPair
        (towerIncl R.tangentTower h x)
        (towerIncl R.tangentTower h y) =
      (R.prob i).fisherPair x y := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      simp
    · have h' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne h hij)
      rw [towerIncl_succ_right R.tangentTower h']
      simp only [LinearMap.comp_apply]
      change (R.prob (j + 1)).fisherPair
          (probWeightedPush (R.prob j) (R.prob (j + 1)) (R.proj j)
            (towerIncl R.tangentTower h' x))
          (probWeightedPush (R.prob j) (R.prob (j + 1)) (R.proj j)
            (towerIncl R.tangentTower h' y)) =
        (R.prob i).fisherPair x y
      rw [fisherPair_probWeightedPush_eq (R.prob j) (R.prob (j + 1))
        (R.proj j) (R.fiber_compat j)]
      exact ih h'

theorem StrictProbabilityRefinementTower.towerRetract_fisherPair_le
    (R : StrictProbabilityRefinementTower.{u}) {i j : ℕ} (h : i ≤ j)
    (x : R.ι j → ℝ) :
    (R.prob i).fisherPair
        (towerRetract R.tangentTower h x)
        (towerRetract R.tangentTower h x) ≤
      (R.prob j).fisherPair x x := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      simp
    · have h' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne h hij)
      rw [towerRetract_succ_right R.tangentTower h']
      simp only [LinearMap.comp_apply]
      refine le_trans (ih h' (R.tangentTower.retract j x)) ?_
      exact fisherPair_fiberSum_le (R.prob j) (R.prob (j + 1))
        (R.proj j) (R.fiber_compat j) x

end ProbabilityRefinement

/-! ## 4. Concrete `ℕ`-Indexed Witnesses on `Fin (k + 1)` -/

section ConcreteWitnesses

/-- Positive geometric reference weights `(1 / 2) ^ i` on `Fin (k + 1)`. -/
def geomWeightStage (k : ℕ) : PositiveWeightStage (Fin (k + 1)) where
  weight i := (1 / 2 : ℝ) ^ (i : ℕ)
  weight_pos _ := by positivity

/-- Concrete non-vacuous `ℕ`-indexed `PositiveWeightTower` on `Fin (k + 1)` with
`Fin.castSuccEmb` transitions. -/
def geomWeightTower : PositiveWeightTower where
  ι k := Fin (k + 1)
  stage := geomWeightStage
  embed _ := Fin.castSuccEmb
  weight_embed _ _ := rfl

/-- Concrete nontrivial separation and stabilization witness on `geomWeightTower`:
`z = stageIncl _ 1 ![1, 2]` is nonzero, has colimit Fisher norm `9`, has
strictly smaller stage-0 projected Fisher norm `1 < 9`, and stabilizes at `9`
for all `k ≥ 1`. -/
theorem geomWeightTower_nontrivial_stabilization_witness :
    let v : geomWeightTower.ι 1 → ℝ := ![1, 2]
    let z : InfoTangentColimit geomWeightTower :=
      stageIncl geomWeightTower.toDirectedRetractTower 1 v
    z ≠ 0 ∧
      colimitFisherPair geomWeightTower z z = 9 ∧
      weightFisherPair (geomWeightTower.stage 0)
          (colimitProj geomWeightTower.toDirectedRetractTower 0 z)
          (colimitProj geomWeightTower.toDirectedRetractTower 0 z) = 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        weightFisherPair (geomWeightTower.stage k)
            (colimitProj geomWeightTower.toDirectedRetractTower k z)
            (colimitProj geomWeightTower.toDirectedRetractTower k z) = 9 := by
  intro v z
  have hcol : colimitFisherPair geomWeightTower z z = 9 := by
    change colimitFisherPair geomWeightTower
        (stageIncl geomWeightTower.toDirectedRetractTower 1 v)
        (stageIncl geomWeightTower.toDirectedRetractTower 1 v) = 9
    rw [colimitFisherPair_stage]
    change weightFisherPair (geomWeightStage 1) v v = 9
    simp [weightFisherPair, geomWeightStage, Fin.sum_univ_two, v]
    norm_num
  have hne : z ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hcol
    simp at hcol
  have hproj0 :
      weightFisherPair (geomWeightTower.stage 0)
          (colimitProj geomWeightTower.toDirectedRetractTower 0 z)
          (colimitProj geomWeightTower.toDirectedRetractTower 0 z) = 1 := by
    change weightFisherPair (geomWeightTower.stage 0)
        (colimitProj geomWeightTower.toDirectedRetractTower 0
          (stageIncl geomWeightTower.toDirectedRetractTower 1 v))
        (colimitProj geomWeightTower.toDirectedRetractTower 0
          (stageIncl geomWeightTower.toDirectedRetractTower 1 v)) = 1
    rw [colimitProj_stageIncl_of_le geomWeightTower.toDirectedRetractTower (Nat.zero_le 1) v]
    change weightFisherPair (geomWeightStage 0)
        (pullTangent Fin.castSuccEmb v) (pullTangent Fin.castSuccEmb v) = 1
    simp [weightFisherPair, geomWeightStage, pullTangent, v]
  refine ⟨hne, hcol, hproj0, fun k hk => ?_⟩
  change weightFisherPair (geomWeightTower.stage k)
      (colimitProj geomWeightTower.toDirectedRetractTower k
        (stageIncl geomWeightTower.toDirectedRetractTower 1 v))
      (colimitProj geomWeightTower.toDirectedRetractTower k
        (stageIncl geomWeightTower.toDirectedRetractTower 1 v)) = 9
  rw [colimitProj_stageIncl_of_le' geomWeightTower.toDirectedRetractTower hk v,
    towerIncl_weightFisherPair geomWeightTower hk]
  simpa [z] using hcol

/-- Dyadic atom-splitting probability density on `Fin (k + 1)`:
`p_k(i) = 2^(-(i+1))` for `i < k` and `p_k(k) = 2^(-k)`. -/
def dyadicRefineProbFun (k : ℕ) (i : Fin (k + 1)) : ℝ :=
  if (i : ℕ) < k then (1 / 2 : ℝ) ^ ((i : ℕ) + 1) else (1 / 2 : ℝ) ^ k

theorem dyadicRefineProbFun_pos (k : ℕ) (i : Fin (k + 1)) :
    0 < dyadicRefineProbFun k i := by
  unfold dyadicRefineProbFun
  split_ifs <;> positivity

theorem dyadicRefineProbFun_sum (k : ℕ) :
    ∑ i : Fin (k + 1), dyadicRefineProbFun k i = 1 := by
  induction k with
  | zero =>
    simp [dyadicRefineProbFun]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hlast : dyadicRefineProbFun (k + 1) (Fin.last (k + 1)) = (1 / 2 : ℝ) ^ (k + 1) := by
      simp [dyadicRefineProbFun]
    have hcast :
        (∑ i : Fin (k + 1), dyadicRefineProbFun (k + 1) i.castSucc) =
          ∑ i : Fin (k + 1),
            (dyadicRefineProbFun k i -
              if i = Fin.last k then (1 / 2 : ℝ) ^ (k + 1) else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [dyadicRefineProbFun]
        ring
      · have hjk : (j : ℕ) < k := j.isLt
        have hjk1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hjk
        have hne : j.castSucc ≠ Fin.last k := Fin.castSucc_ne_last j
        simp [dyadicRefineProbFun, hjk, hjk1, hne]
    rw [hlast, hcast, Finset.sum_sub_distrib, ih, Finset.sum_ite_eq']
    simp

/-- Normalized `StrictProbability` distribution at stage `k` on `Fin (k + 1)`. -/
def dyadicRefineProb (k : ℕ) : StrictProbability (Fin (k + 1)) where
  probability := dyadicRefineProbFun k
  probability_pos := dyadicRefineProbFun_pos k
  sum_probability := dyadicRefineProbFun_sum k

/-- Coarse-graining map `Fin (k + 2) → Fin (k + 1)` merging the last two atoms. -/
def dyadicRefineProj (k : ℕ) (i : Fin (k + 2)) : Fin (k + 1) :=
  if h : (i : ℕ) < k + 1 then ⟨i, h⟩ else Fin.last k

theorem dyadicRefineProj_castSucc (k : ℕ) (a : Fin (k + 1)) :
    dyadicRefineProj k (Fin.castSuccEmb a) = a := by
  simp [dyadicRefineProj, a.isLt]

theorem dyadicRefineProj_fiber_compat (k : ℕ) (a : Fin (k + 1)) :
    ∑ b ∈ Finset.univ.filter (fun b => dyadicRefineProj k b = a),
        (dyadicRefineProb (k + 1)).probability b =
      (dyadicRefineProb k).probability a := by
  change ∑ b ∈ Finset.univ.filter (fun b => dyadicRefineProj k b = a),
      dyadicRefineProbFun (k + 1) b = dyadicRefineProbFun k a
  refine Fin.lastCases ?_ (fun j => ?_) a
  · have hfilter :
        Finset.univ.filter (fun b : Fin (k + 2) => dyadicRefineProj k b = Fin.last k) =
          {(Fin.last k).castSucc, Fin.last (k + 1)} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hb
        unfold dyadicRefineProj at hb
        split_ifs at hb with hlt
        · left
          have hval := congrArg Fin.val hb
          exact Fin.ext (by simpa using hval)
        · right
          have hb_le : (b : ℕ) ≤ k + 1 := Nat.le_of_lt_succ b.isLt
          have hb_ge : k + 1 ≤ (b : ℕ) := Nat.le_of_not_lt hlt
          exact Fin.ext (by simpa using le_antisymm hb_le hb_ge)
      · rintro (rfl | rfl)
        · simp only [dyadicRefineProj, Fin.val_castSucc, Fin.val_last, lt_add_iff_pos_right,
            Nat.zero_lt_succ, ↓reduceDIte]
          exact Fin.ext rfl
        · simp [dyadicRefineProj]
    have hne : (Fin.last k).castSucc ≠ Fin.last (k + 1) := by
      intro heq
      have hval := congrArg Fin.val heq
      simp at hval
    rw [hfilter, Finset.sum_pair hne]
    simp [dyadicRefineProbFun]
    ring
  · have hfilter :
        Finset.univ.filter (fun b : Fin (k + 2) => dyadicRefineProj k b = j.castSucc) =
          {j.castSucc.castSucc} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hb
        unfold dyadicRefineProj at hb
        split_ifs at hb with hlt
        · have hval := congrArg Fin.val hb
          exact Fin.ext (by simpa using hval)
        · exfalso
          have hval := congrArg Fin.val hb
          simp only [Fin.val_castSucc, Fin.val_last] at hval
          exact Nat.ne_of_lt j.isLt hval.symm
      · rintro rfl
        have hlt : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt j.isLt
        simp only [dyadicRefineProj, Fin.val_castSucc, hlt, ↓reduceDIte]
        exact Fin.ext rfl
    rw [hfilter, Finset.sum_singleton]
    have hjk : (j : ℕ) < k := j.isLt
    have hjk1 : (j : ℕ) < k + 1 := Nat.lt_succ_of_lt hjk
    simp [dyadicRefineProbFun, hjk, hjk1]

/-- Concrete `ℕ`-indexed `StrictProbabilityRefinementTower` on `Fin (k + 1)`
with dyadic atom-splitting distributions. -/
def dyadicRefineTower : StrictProbabilityRefinementTower where
  ι k := Fin (k + 1)
  prob := dyadicRefineProb
  proj := dyadicRefineProj
  sec _ := Fin.castSuccEmb
  proj_sec := dyadicRefineProj_castSucc
  fiber_compat := dyadicRefineProj_fiber_compat

/-- Concrete witness of strict Fisher-Rao contraction and probability-weighted
isometry at step `0 → 1` of `dyadicRefineTower`. -/
theorem dyadicRefineTower_step_zero_witness :
    let h : Fin 2 → ℝ := ![1, -1]
    let g : Fin 1 → ℝ := ![2]
    (dyadicRefineTower.prob 0).fisherPair (fiberSum (dyadicRefineTower.proj 0) h)
        (fiberSum (dyadicRefineTower.proj 0) h) = 0 ∧
      (dyadicRefineTower.prob 1).fisherPair h h = 4 ∧
      (dyadicRefineTower.prob 1).fisherPair
        (probWeightedPush (dyadicRefineTower.prob 0) (dyadicRefineTower.prob 1)
          (dyadicRefineTower.proj 0) g)
        (probWeightedPush (dyadicRefineTower.prob 0) (dyadicRefineTower.prob 1)
          (dyadicRefineTower.proj 0) g) =
      (dyadicRefineTower.prob 0).fisherPair g g := by
  intro h g
  refine ⟨?_, ?_, ?_⟩
  · change (dyadicRefineProb 0).fisherPair (fiberSum (dyadicRefineProj 0) h)
        (fiberSum (dyadicRefineProj 0) h) = 0
    have hsum : fiberSum (dyadicRefineProj 0) h (0 : Fin 1) = 0 := by
      simp [dyadicRefineProj, fiberSum, Finset.sum_filter, Fin.sum_univ_two, h]
    unfold StrictProbability.fisherPair
    rw [Fin.sum_univ_one, hsum]
    ring
  · change (dyadicRefineProb 1).fisherPair h h = 4
    simp [dyadicRefineProb, dyadicRefineProbFun, StrictProbability.fisherPair,
      Fin.sum_univ_two, h]
    norm_num
  · exact fisherPair_probWeightedPush_eq (dyadicRefineTower.prob 0) (dyadicRefineTower.prob 1)
      (dyadicRefineTower.proj 0) (dyadicRefineTower.fiber_compat 0) g g

end ConcreteWitnesses

end InfoGeometry.Canonical.FiniteInformationStageColimit

end noncomputable section
