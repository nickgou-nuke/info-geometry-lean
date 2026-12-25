/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.FilteredDirectInverseColimit
import InfoGeometry.Canonical.FilteredDirectInverseDualLimitBridge
import InfoGeometry.Canonical.CategoryTheoryConeUniqueness
import Mathlib.Algebra.Colimit.Module
import Mathlib.Tactic

/-!
# Directed Domain Colimits and Global Colimit-to-Stage Projection Operators

This module formalizes filtered inductive colimits of sequential domain towers
equipped with compatible retraction maps back to every finite stage, together
with the general directed-poset union equivalence for monotone families of sets:

1. **`DirectedRetractTower`**: An `ℕ`-indexed tower of `R`-modules `X n` equipped
   with linear stage embeddings `iota n : X n →ₗ[R] X (n + 1)` and left-inverse
   linear retractions `retract n : X (n + 1) →ₗ[R] X n`, iterated transition maps
   `towerIncl` / `towerRetract`, and a `DirectedSystem` instance.
2. **Global Projection Operators on `DomainColimit`**: Using Mathlib's
   `Module.DirectLimit X (fun i j h => towerIncl T h)`, we construct the global
   linear projection `colimitProj T k : DomainColimit T →ₗ[R] X k` and nested
   projector `stageProjector T k := (stageIncl T k).comp (colimitProj T k)`, proving:
   - `colimitProj_comp_stageIncl`: local left-inverse recovery `Π_k ∘ κ_k = id`;
   - `colimitProj_retract_compat`: projective compatibility `r_{jk} ∘ Π_j = Π_k`;
   - `stageProjector_idem`: idempotence `E_k^2 = E_k`;
   - `stageProjector_nested_left` & `stageProjector_nested_right`:
     `E_j ∘ E_k = E_k` and `E_k ∘ E_j = E_k` for `k ≤ j`;
   - `stageProjector_stabilizes`: finite-stage stabilization
     `∀ z, ∃ k₀, ∀ k ≥ k₀, E_k z = z`.
3. **Categorical Compatibility**: Connects `DirectedRetractTower` to
   `FilteredColimit.DirectInductiveSystem`, `InductiveCocone`, and
   `FilteredColimit.DualLimitBridge.IsDualInverseFamily`.
4. **Concrete Coordinate-Tower Witness**: Instantiates the framework on nested
   finite Euclidean coordinate domains `Fin (k + 1) → ℝ` with zero-padded
   `Fin.snoc` inclusions and prefix-truncation retractions, with an explicit
   nontrivial separation and stabilization witness.
5. **Directed-Poset Set-Domain Union Equivalence**: For any `[Preorder I]` with
   `[IsDirectedOrder I]` and monotone `X : I → Set Ω`, proves the colimit
   quotient of `Σ i, X i` is equivalent to `⋃ i, X i`, with injective stage
   inclusions and well-typed guarded/partial restriction back to `X k`.
-/

noncomputable section

namespace InfoGeometry.Canonical.DirectedDomainColimitProjections

universe u v

/-! ## 1. Sequential Directed Retract Towers and Iterated Transitions -/

/-- A sequential tower of `R`-modules `(X n)` with upward linear embeddings
`iota n` and downward linear retractions `retract n` satisfying
`retract n ∘ₗ iota n = LinearMap.id`. -/
structure DirectedRetractTower (R : Type u) [Ring R] (X : ℕ → Type v)
    [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)] where
  iota : ∀ n : ℕ, X n →ₗ[R] X (n + 1)
  retract : ∀ n : ℕ, X (n + 1) →ₗ[R] X n
  retract_comp_iota : ∀ n : ℕ, (retract n).comp (iota n) = LinearMap.id

section TowerOperations

variable {R : Type u} [Ring R] {X : ℕ → Type v}
variable [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]

/-- Every one-step embedding `T.iota n` is injective because `T.retract n` is a
left inverse. -/
theorem DirectedRetractTower.iota_inj (T : DirectedRetractTower R X) (n : ℕ) :
    Function.Injective (T.iota n) := by
  intro x y hxy
  have hret := congrArg (T.retract n) hxy
  have hx := LinearMap.congr_fun (T.retract_comp_iota n) x
  have hy := LinearMap.congr_fun (T.retract_comp_iota n) y
  exact hx.symm.trans (hret.trans hy)

/-- Iterated upward linear transition map `X i →ₗ[R] X j` for `i ≤ j`. -/
def towerIncl (T : DirectedRetractTower R X) : ∀ {i j : ℕ}, i ≤ j → (X i →ₗ[R] X j)
  | _, 0, h => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
  | i, j + 1, h =>
    if hij : i = j + 1 then hij ▸ LinearMap.id
    else (T.iota j).comp (towerIncl T (Nat.le_of_lt_succ (lt_of_le_of_ne h hij)))

/-- Iterated downward linear retraction map `X j →ₗ[R] X i` for `i ≤ j`. -/
def towerRetract (T : DirectedRetractTower R X) : ∀ {i j : ℕ}, i ≤ j → (X j →ₗ[R] X i)
  | _, 0, h => (Nat.eq_zero_of_le_zero h) ▸ LinearMap.id
  | i, j + 1, h =>
    if hij : i = j + 1 then hij ▸ LinearMap.id
    else (towerRetract T (Nat.le_of_lt_succ (lt_of_le_of_ne h hij))).comp (T.retract j)

@[simp]
theorem towerIncl_refl (T : DirectedRetractTower R X) (i : ℕ) :
    towerIncl T (le_refl i) = LinearMap.id := by
  cases i with
  | zero => rfl
  | succ j => simp [towerIncl]

@[simp]
theorem towerRetract_refl (T : DirectedRetractTower R X) (i : ℕ) :
    towerRetract T (le_refl i) = LinearMap.id := by
  cases i with
  | zero => rfl
  | succ j => simp [towerRetract]

theorem towerIncl_succ_right (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j) :
    towerIncl T (Nat.le_succ_of_le h) = (T.iota j).comp (towerIncl T h) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [towerIncl, hne]

theorem towerRetract_succ_right (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j) :
    towerRetract T (Nat.le_succ_of_le h) = (towerRetract T h).comp (T.retract j) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le h)
  simp [towerRetract, hne]

@[simp]
theorem towerIncl_succ (T : DirectedRetractTower R X) (i : ℕ) :
    towerIncl T (Nat.le_succ i) = T.iota i := by
  rw [towerIncl_succ_right T (le_refl i), towerIncl_refl, LinearMap.comp_id]

@[simp]
theorem towerRetract_succ (T : DirectedRetractTower R X) (i : ℕ) :
    towerRetract T (Nat.le_succ i) = T.retract i := by
  rw [towerRetract_succ_right T (le_refl i), towerRetract_refl, LinearMap.id_comp]

theorem towerIncl_trans (T : DirectedRetractTower R X) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (towerIncl T hjk).comp (towerIncl T hij) = towerIncl T (le_trans hij hjk) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq
      simp
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjk_eq)
      have hik' : i ≤ k := le_trans hij hjk'
      rw [towerIncl_succ_right T hjk', towerIncl_succ_right T hik',
        LinearMap.comp_assoc, ih hjk']

theorem towerRetract_trans (T : DirectedRetractTower R X) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    (towerRetract T hij).comp (towerRetract T hjk) = towerRetract T (le_trans hij hjk) := by
  induction k with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hij
    simp
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq
      simp
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjk_eq)
      have hik' : i ≤ k := le_trans hij hjk'
      rw [towerRetract_succ_right T hjk', towerRetract_succ_right T hik',
        ← LinearMap.comp_assoc, ih hjk']

@[simp]
theorem towerRetract_towerIncl_apply (T : DirectedRetractTower R X) {i j : ℕ}
    (h : i ≤ j) (x : X i) :
    towerRetract T h (towerIncl T h x) = x := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero h
    simp
  | succ j ih =>
    by_cases hij : i = j + 1
    · subst hij
      simp
    · have h' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne h hij)
      rw [towerRetract_succ_right T h', towerIncl_succ_right T h']
      simp only [LinearMap.comp_apply]
      have hstep := LinearMap.congr_fun (T.retract_comp_iota j) (towerIncl T h' x)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at hstep
      rw [hstep, ih h']

@[simp]
theorem towerRetract_comp_towerIncl (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j) :
    (towerRetract T h).comp (towerIncl T h) = LinearMap.id := by
  ext x
  exact towerRetract_towerIncl_apply T h x

theorem towerIncl_injective (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j) :
    Function.Injective (towerIncl T h) := by
  intro x y hxy
  have hret := congrArg (towerRetract T h) hxy
  simpa [towerRetract_towerIncl_apply T h] using hret

theorem towerRetract_surjective (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (towerRetract T h) :=
  fun x => ⟨towerIncl T h x, towerRetract_towerIncl_apply T h x⟩

/-- `DirectedSystem` instance for `towerIncl T`, required by `Module.DirectLimit`. -/
instance directedSystem (T : DirectedRetractTower R X) :
    DirectedSystem X (fun _ _ h => towerIncl T h) where
  map_self i x := by
    change towerIncl T (le_refl i) x = x
    simp
  map_map _ _ _ hij hjk x := by
    change towerIncl T hjk (towerIncl T hij x) = towerIncl T (le_trans hij hjk) x
    exact LinearMap.congr_fun (towerIncl_trans T hij hjk) x

end TowerOperations

/-! ## 2. Filtered Colimit and Global Projection / Retraction Operators -/

section ColimitProjections

variable {R : Type u} [Ring R] {X : ℕ → Type v}
variable [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]

/-- Filtered inductive colimit of the sequential domain tower `T`, using Mathlib's
exact `Module.DirectLimit X (fun i j h => towerIncl T h)` signature. -/
abbrev DomainColimit (T : DirectedRetractTower R X) : Type v :=
  Module.DirectLimit X (fun _ _ h => towerIncl T h)

/-- Canonical stage inclusion `κ_k : X k →ₗ[R] DomainColimit T`. -/
def stageIncl (T : DirectedRetractTower R X) (k : ℕ) :
    X k →ₗ[R] DomainColimit T :=
  Module.DirectLimit.of R ℕ X (fun _ _ h => towerIncl T h) k

@[simp]
theorem stageIncl_comp_towerIncl (T : DirectedRetractTower R X) {i j : ℕ} (h : i ≤ j)
    (x : X i) :
    stageIncl T j (towerIncl T h x) = stageIncl T i x :=
  Module.DirectLimit.of_f

private def projCoconeLeg (T : DirectedRetractTower R X) (k j : ℕ) :
    X j →ₗ[R] X k :=
  if h : k ≤ j then towerRetract T h else towerIncl T (le_of_not_ge h)

private theorem projCoconeLeg_compat (T : DirectedRetractTower R X) (k : ℕ)
    (i j : ℕ) (hij : i ≤ j) (x : X i) :
    projCoconeLeg T k j (towerIncl T hij x) = projCoconeLeg T k i x := by
  simp only [projCoconeLeg]
  split_ifs with hkj hki hki
  · have hcomp := towerRetract_trans T hki hij
    have hret : towerRetract T hkj (towerIncl T hij x) =
        towerRetract T hki (towerRetract T hij (towerIncl T hij x)) := by
      simpa using (LinearMap.congr_fun hcomp (towerIncl T hij x)).symm
    rw [hret, towerRetract_towerIncl_apply T hij x]
  · have hik : i ≤ k := le_of_not_ge hki
    have hcomp := towerIncl_trans T hik hkj
    have hincl : towerIncl T hij x = towerIncl T hkj (towerIncl T hik x) := by
      simpa using (LinearMap.congr_fun hcomp x).symm
    rw [hincl, towerRetract_towerIncl_apply T hkj (towerIncl T hik x)]
  · exact absurd (le_trans hki hij) hkj
  · have hjk : j ≤ k := le_of_not_ge hkj
    exact LinearMap.congr_fun (towerIncl_trans T hij hjk) x

/-- Canonical global linear projection `Π_k : DomainColimit T →ₗ[R] X k` back to
finite stage `k`, constructed from the universal property of `Module.DirectLimit`. -/
def colimitProj (T : DirectedRetractTower R X) (k : ℕ) :
    DomainColimit T →ₗ[R] X k :=
  Module.DirectLimit.lift R ℕ X (fun _ _ h => towerIncl T h)
    (projCoconeLeg T k) (projCoconeLeg_compat T k)

@[simp]
theorem colimitProj_stageIncl_of_le (T : DirectedRetractTower R X) {k j : ℕ}
    (h : k ≤ j) (x : X j) :
    colimitProj T k (stageIncl T j x) = towerRetract T h x := by
  unfold colimitProj stageIncl
  rw [Module.DirectLimit.lift_of]
  simp [projCoconeLeg, h]

@[simp]
theorem colimitProj_stageIncl_of_le' (T : DirectedRetractTower R X) {j k : ℕ}
    (h : j ≤ k) (x : X j) :
    colimitProj T k (stageIncl T j x) = towerIncl T h x := by
  unfold colimitProj stageIncl
  rw [Module.DirectLimit.lift_of]
  by_cases hkj : k ≤ j
  · obtain rfl : j = k := le_antisymm h hkj
    simp [projCoconeLeg]
  · simp [projCoconeLeg, hkj]

/-- Left-inverse local recovery: `Π_k (κ_k x) = x`. -/
@[simp]
theorem colimitProj_comp_stageIncl (T : DirectedRetractTower R X) (k : ℕ) (x : X k) :
    colimitProj T k (stageIncl T k x) = x := by
  rw [colimitProj_stageIncl_of_le T (le_refl k) x, towerRetract_refl]
  rfl

theorem colimitProj_comp_stageIncl_linear (T : DirectedRetractTower R X) (k : ℕ) :
    (colimitProj T k).comp (stageIncl T k) = LinearMap.id := by
  ext x
  exact colimitProj_comp_stageIncl T k x

/-- Every finite-stage inclusion `stageIncl T k : X k →ₗ[R] DomainColimit T` is
injective. -/
theorem stageIncl_injective (T : DirectedRetractTower R X) (k : ℕ) :
    Function.Injective (stageIncl T k) :=
  Function.LeftInverse.injective (colimitProj_comp_stageIncl T k)

/-- Global projections are surjective onto every finite stage `X k`. -/
theorem colimitProj_surjective (T : DirectedRetractTower R X) (k : ℕ) :
    Function.Surjective (colimitProj T k) :=
  fun x => ⟨stageIncl T k x, colimitProj_comp_stageIncl T k x⟩

/-- Projective compatibility across stages: for `k ≤ j`,
`towerRetract T h (colimitProj T j z) = colimitProj T k z`. -/
theorem colimitProj_retract_compat (T : DirectedRetractTower R X) {k j : ℕ}
    (h : k ≤ j) (z : DomainColimit T) :
    towerRetract T h (colimitProj T j z) = colimitProj T k z := by
  let : DirectedSystem X (fun _ _ hij => towerIncl T hij) := directedSystem T
  refine Module.DirectLimit.induction_on z ?_
  intro m x
  change towerRetract T h (colimitProj T j (stageIncl T m x)) =
    colimitProj T k (stageIncl T m x)
  by_cases hjm : j ≤ m
  · have hkm : k ≤ m := le_trans h hjm
    rw [colimitProj_stageIncl_of_le T hjm x, colimitProj_stageIncl_of_le T hkm x]
    exact LinearMap.congr_fun (towerRetract_trans T h hjm) x
  · have hmj : m ≤ j := le_of_not_ge hjm
    rw [colimitProj_stageIncl_of_le' T hmj x]
    by_cases hkm : k ≤ m
    · rw [colimitProj_stageIncl_of_le T hkm x]
      have hcomp := towerRetract_trans T hkm hmj
      have hret : towerRetract T h (towerIncl T hmj x) =
          towerRetract T hkm (towerRetract T hmj (towerIncl T hmj x)) := by
        simpa using (LinearMap.congr_fun hcomp (towerIncl T hmj x)).symm
      rw [hret, towerRetract_towerIncl_apply T hmj x]
    · have hmk : m ≤ k := le_of_not_ge hkm
      rw [colimitProj_stageIncl_of_le' T hmk x]
      have hcomp := towerIncl_trans T hmk h
      have hincl : towerIncl T hmj x = towerIncl T h (towerIncl T hmk x) := by
        simpa using (LinearMap.congr_fun hcomp x).symm
      rw [hincl, towerRetract_towerIncl_apply T h (towerIncl T hmk x)]

/-- Nested colimit projector onto stage `k`: `E_k := κ_k ∘ₗ Π_k`. -/
def stageProjector (T : DirectedRetractTower R X) (k : ℕ) :
    DomainColimit T →ₗ[R] DomainColimit T :=
  (stageIncl T k).comp (colimitProj T k)

/-- Every stage projector is idempotent: `E_k (E_k z) = E_k z`. -/
@[simp]
theorem stageProjector_idem (T : DirectedRetractTower R X) (k : ℕ)
    (z : DomainColimit T) :
    stageProjector T k (stageProjector T k z) = stageProjector T k z := by
  simp [stageProjector]

/-- Left-nested projector absorption: for `k ≤ j`, `E_j (E_k z) = E_k z`. -/
theorem stageProjector_nested_left (T : DirectedRetractTower R X) {k j : ℕ}
    (h : k ≤ j) (z : DomainColimit T) :
    stageProjector T j (stageProjector T k z) = stageProjector T k z := by
  simp only [stageProjector, LinearMap.comp_apply]
  rw [← stageIncl_comp_towerIncl T h (colimitProj T k z)]
  rw [colimitProj_comp_stageIncl]

/-- Right-nested projector absorption: for `k ≤ j`, `E_k (E_j z) = E_k z`. -/
theorem stageProjector_nested_right (T : DirectedRetractTower R X) {k j : ℕ}
    (h : k ≤ j) (z : DomainColimit T) :
    stageProjector T k (stageProjector T j z) = stageProjector T k z := by
  simp only [stageProjector, LinearMap.comp_apply]
  rw [colimitProj_stageIncl_of_le T h (colimitProj T j z)]
  rw [colimitProj_retract_compat T h z]

/-- Finite-stage stabilization: every element `z` of the colimit is fixed by
all sufficiently high stage projectors `E_k`. -/
theorem stageProjector_stabilizes (T : DirectedRetractTower R X)
    (z : DomainColimit T) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → stageProjector T k z = z := by
  let : DirectedSystem X (fun _ _ hij => towerIncl T hij) := directedSystem T
  obtain ⟨k₀, x, rfl⟩ := Module.DirectLimit.exists_of z
  refine ⟨k₀, fun k hk => ?_⟩
  change stageProjector T k (stageIncl T k₀ x) = stageIncl T k₀ x
  simp only [stageProjector, LinearMap.comp_apply]
  rw [colimitProj_stageIncl_of_le' T hk x, stageIncl_comp_towerIncl]

end ColimitProjections

/-! ## 3. Bridges to `FilteredDirectInverseColimit`, `DualLimitBridge`, and `CategoryTheoryConeUniqueness` -/

section CategoricalBridges

open CategoryTheory
open CategoryTheory.Limits

variable {R : Type} [CommRing R] {X : ℕ → Type}
variable [∀ n, AddCommGroup (X n)] [∀ n, Module R (X n)]

/-- View a `DirectedRetractTower R X` as a `FilteredColimit.DirectInductiveSystem`. -/
def DirectedRetractTower.toDirectInductiveSystem
    (T : DirectedRetractTower R X) :
    FilteredColimit.DirectInductiveSystem R ℕ X where
  f := fun h => towerIncl T h
  f_id := towerIncl_refl T
  f_comp := fun hij hjk => towerIncl_trans T hij hjk

/-- For any stage `k` and stage functional `φ : X k →ₗ[R] R`, the family
`fun j => φ.comp (colimitProj T k ∘ₗ stageIncl T j)` forms a compatible dual
inverse family on `T.toDirectInductiveSystem`. -/
theorem colimitProj_induces_dualInverseFamily
    (T : DirectedRetractTower R X) (k : ℕ) (φ : X k →ₗ[R] R) :
    FilteredColimit.DualLimitBridge.IsDualInverseFamily
      T.toDirectInductiveSystem
      (fun j => φ.comp ((colimitProj T k).comp (stageIncl T j))) := by
  intro i j hij
  ext x
  change φ (colimitProj T k (stageIncl T j (towerIncl T hij x))) =
    φ (colimitProj T k (stageIncl T i x))
  rw [stageIncl_comp_towerIncl T hij x]

/-- Universal colimiting cocone apex comparison: any colimiting cocone over the
`ModuleCat` diagram of `T.toDirectInductiveSystem` is canonically isomorphic to
Mathlib's `colimit` apex via mutually inverse morphisms. -/
theorem directedRetractTower_cocone_inversePair
    (T : DirectedRetractTower R X)
    {s : Cocone (FilteredColimit.Native.moduleDiagram T.toDirectInductiveSystem)}
    (hs : IsColimit s) :
    ∃ (f : s.pt ⟶ colimit (FilteredColimit.Native.moduleDiagram T.toDirectInductiveSystem)),
      ∃ (g : colimit (FilteredColimit.Native.moduleDiagram T.toDirectInductiveSystem) ⟶ s.pt),
      f ≫ g = 𝟙 s.pt ∧
      g ≫ f = 𝟙 (colimit (FilteredColimit.Native.moduleDiagram T.toDirectInductiveSystem)) :=
  InfoGeometry.Canonical.CategoryTheoryConeUniqueness.colimitCocone_apex_inversePair
    hs
    (colimit.isColimit (FilteredColimit.Native.moduleDiagram T.toDirectInductiveSystem))

end CategoricalBridges

/-! ## 4. Concrete Euclidean Coordinate-Tower Witness (`Fin (k + 1) → ℝ`) -/

section ConcreteCoordinateTower

/-- Prefix zero-extension embedding `(Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ)`. -/
def finCoordIota (k : ℕ) : (Fin (k + 1) → ℝ) →ₗ[ℝ] (Fin (k + 2) → ℝ) where
  toFun v := Fin.snoc v (0 : ℝ)
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Prefix truncation retraction `(Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ)`. -/
def finCoordRetract (k : ℕ) : (Fin (k + 2) → ℝ) →ₗ[ℝ] (Fin (k + 1) → ℝ) where
  toFun w i := w i.castSucc
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem finCoordRetract_comp_finCoordIota (k : ℕ) :
    (finCoordRetract k).comp (finCoordIota k) = LinearMap.id := by
  ext v i
  simp [finCoordRetract, finCoordIota]

/-- Concrete non-vacuous `DirectedRetractTower` on nested finite Euclidean
coordinate spaces `Fin (k + 1) → ℝ`. -/
def finCoordTower : DirectedRetractTower ℝ (fun k => Fin (k + 1) → ℝ) where
  iota := finCoordIota
  retract := finCoordRetract
  retract_comp_iota := finCoordRetract_comp_finCoordIota

/-- Concrete nontriviality and stabilization witness on `finCoordTower`:
`z = stageIncl finCoordTower 1 ![3, 7]` is nonzero (`colimitProj` at stage `1`
recovers `![3, 7]`), is strictly truncated at stage `0`
(`stageProjector finCoordTower 0 z ≠ z`), and stabilizes for all `k ≥ 1`. -/
theorem finCoordTower_nontrivial_stabilization_witness :
    let v : Fin 2 → ℝ := ![3, 7]
    let z : DomainColimit finCoordTower := stageIncl finCoordTower 1 v
    colimitProj finCoordTower 1 z = v ∧
      stageProjector finCoordTower 0 z ≠ z ∧
      ∀ k : ℕ, 1 ≤ k → stageProjector finCoordTower k z = z := by
  intro v z
  refine ⟨colimitProj_comp_stageIncl finCoordTower 1 v, ?_, fun k hk => ?_⟩
  · intro h0
    have h1 : (colimitProj finCoordTower 1 (stageProjector finCoordTower 0 z)) 1 =
        (colimitProj finCoordTower 1 z) 1 :=
      congrArg (fun w => (colimitProj finCoordTower 1 w) 1) h0
    have hleft : colimitProj finCoordTower 1 (stageProjector finCoordTower 0 z) =
        towerIncl finCoordTower (Nat.zero_le 1) (colimitProj finCoordTower 0 z) := by
      simp [stageProjector, colimitProj_stageIncl_of_le' finCoordTower (Nat.zero_le 1)]
    have hproj0 : colimitProj finCoordTower 0 z = finCoordRetract 0 v := by
      simpa [z, finCoordTower] using
        colimitProj_stageIncl_of_le finCoordTower (Nat.zero_le 1) v
    rw [hleft, hproj0] at h1
    have hright : (colimitProj finCoordTower 1 z) 1 = 7 := by
      simp [z, v]
    have hzero :
        (towerIncl finCoordTower (Nat.zero_le 1) (finCoordRetract 0 v)) 1 = 0 := by
      simp only [finCoordTower, towerIncl_succ, finCoordIota, LinearMap.coe_mk, AddHom.coe_mk]
      have hlast : (1 : Fin 2) = Fin.last 1 := rfl
      rw [hlast, Fin.snoc_last]
    linarith
  · simp only [stageProjector, LinearMap.comp_apply, z]
    rw [colimitProj_stageIncl_of_le' finCoordTower hk v, stageIncl_comp_towerIncl]

end ConcreteCoordinateTower

/-! ## 5. General Directed-Poset Set-Domain Colimit Union Equivalence -/

section DirectedSetDomainColimit

variable {I : Type u} [Preorder I] [IsDirectedOrder I]
variable {Ω : Type v} (X : I → Set Ω) (hmono : ∀ {i j : I}, i ≤ j → X i ⊆ X j)

/-- Directed-system equivalence relation on `Σ i, X i`: two stage elements are
equivalent iff they have equal image in some common upper-bound stage `X k`. -/
def SetDomainColimitRel (a b : Σ i, X i) : Prop :=
  ∃ (k : I) (hik : a.1 ≤ k) (hjk : b.1 ≤ k),
    (⟨a.2.1, hmono hik a.2.2⟩ : X k) = ⟨b.2.1, hmono hjk b.2.2⟩

theorem setDomainColimitRel_equivalence :
    Equivalence (SetDomainColimitRel X hmono) where
  refl a := ⟨a.1, le_rfl, le_rfl, rfl⟩
  symm := by
    rintro a b ⟨k, hik, hjk, heq⟩
    exact ⟨k, hjk, hik, heq.symm⟩
  trans := by
    rintro a b c ⟨k₁, hik₁, hjk₁, heq₁⟩ ⟨k₂, hjk₂, hlk₂, heq₂⟩
    obtain ⟨k, hk₁, hk₂⟩ := exists_ge_ge k₁ k₂
    refine ⟨k, le_trans hik₁ hk₁, le_trans hlk₂ hk₂, ?_⟩
    apply Subtype.ext
    have h₁ : (a.2 : Ω) = (b.2 : Ω) := congrArg Subtype.val heq₁
    have h₂ : (b.2 : Ω) = (c.2 : Ω) := congrArg Subtype.val heq₂
    exact h₁.trans h₂

/-- `Setoid` on `Σ i, X i` defining the directed-poset set-domain colimit. -/
def setDomainSetoid : Setoid (Σ i, X i) where
  r := SetDomainColimitRel X hmono
  iseqv := setDomainColimitRel_equivalence X hmono

/-- Filtered colimit of a monotone family of set domains `X : I → Set Ω`. -/
def SetDomainColimit : Type (max u v) :=
  Quotient (setDomainSetoid X hmono)

/-- Canonical stage inclusion `X k → SetDomainColimit X hmono`. -/
def setStageIncl (k : I) (x : X k) : SetDomainColimit X hmono :=
  Quotient.mk (setDomainSetoid X hmono) ⟨k, x⟩

theorem setStageIncl_comp_mono {i j : I} (h : i ≤ j) (x : X i) :
    setStageIncl X hmono j ⟨x.1, hmono h x.2⟩ = setStageIncl X hmono i x := by
  apply Quotient.sound
  exact ⟨j, le_rfl, h, rfl⟩

theorem setStageIncl_injective (k : I) :
    Function.Injective (setStageIncl X hmono k) := by
  intro x y hxy
  obtain ⟨_, _, _, heq⟩ := Quotient.exact hxy
  exact Subtype.ext (by simpa using congrArg Subtype.val heq)

/-- Natural equivalence between the filtered colimit `SetDomainColimit X hmono`
and the directed union `⋃ i, X i`. -/
def setDomainColimitEquivUnion :
    SetDomainColimit X hmono ≃ (⋃ i, X i) where
  toFun :=
    Quotient.lift (fun a => ⟨a.2.1, Set.mem_iUnion.mpr ⟨a.1, a.2.2⟩⟩) (by
      rintro a b ⟨_, _, _, heq⟩
      exact Subtype.ext (congrArg Subtype.val heq : a.2.1 = b.2.1))
  invFun z :=
    let i := Classical.choose (Set.mem_iUnion.mp z.2)
    setStageIncl X hmono i ⟨z.1, Classical.choose_spec (Set.mem_iUnion.mp z.2)⟩
  left_inv z := by
    refine Quotient.inductionOn z ?_
    rintro ⟨i, x⟩
    change setStageIncl X hmono _ _ = setStageIncl X hmono i x
    apply Quotient.sound
    let hmem : x.1 ∈ ⋃ j, X j := Set.mem_iUnion.mpr ⟨i, x.2⟩
    let j := Classical.choose (Set.mem_iUnion.mp hmem)
    obtain ⟨k, hjk, hik⟩ := exists_ge_ge j i
    exact ⟨k, hjk, hik, rfl⟩
  right_inv z := Subtype.ext rfl

@[simp]
theorem setDomainColimitEquivUnion_stage (k : I) (x : X k) :
    (setDomainColimitEquivUnion X hmono (setStageIncl X hmono k x)).1 = x.1 :=
  rfl

/-- Well-typed partial (membership-guarded `Option`) restriction from the union
`⋃ i, X i` back to stage `X k`. -/
def setUnionRestrictOption (k : I) (z : ⋃ i, X i) : Option (X k) :=
  letI := Classical.propDecidable (z.1 ∈ X k)
  if hz : z.1 ∈ X k then some ⟨z.1, hz⟩ else none

/-- Well-typed partial restriction from `SetDomainColimit X hmono` back to `X k`. -/
def setDomainColimitRestrictOption (k : I) (z : SetDomainColimit X hmono) :
    Option (X k) :=
  setUnionRestrictOption X k (setDomainColimitEquivUnion X hmono z)

/-- Dependent membership-guarded restriction from `SetDomainColimit X hmono` back
to `X k`. -/
def setDomainColimitRestrictGuarded (k : I) (z : SetDomainColimit X hmono)
    (hz : (setDomainColimitEquivUnion X hmono z).1 ∈ X k) : X k :=
  ⟨(setDomainColimitEquivUnion X hmono z).1, hz⟩

@[simp]
theorem setDomainColimitRestrictOption_stage (k : I) (x : X k) :
    setDomainColimitRestrictOption X hmono k (setStageIncl X hmono k x) = some x := by
  simp [setDomainColimitRestrictOption, setUnionRestrictOption, x.2]

@[simp]
theorem setDomainColimitRestrictGuarded_stage (k : I) (x : X k) :
    setDomainColimitRestrictGuarded X hmono k (setStageIncl X hmono k x) x.2 = x :=
  Subtype.ext rfl

theorem setDomainColimitRestrictOption_mono {k j : I} (h : k ≤ j)
    (z : SetDomainColimit X hmono) {x : X k}
    (hx : setDomainColimitRestrictOption X hmono k z = some x) :
    setDomainColimitRestrictOption X hmono j z = some ⟨x.1, hmono h x.2⟩ := by
  simp only [setDomainColimitRestrictOption, setUnionRestrictOption] at hx ⊢
  split_ifs at hx with hzk
  · cases hx
    have hzj : (setDomainColimitEquivUnion X hmono z).1 ∈ X j := hmono h hzk
    simp [hzj]

theorem setDomainColimitRestrictOption_stabilizes (z : SetDomainColimit X hmono) :
    ∃ k₀ : I, ∀ k : I, k₀ ≤ k →
      (setDomainColimitRestrictOption X hmono k z).isSome = true := by
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (setDomainColimitEquivUnion X hmono z).2
  refine ⟨k₀, fun k hk => ?_⟩
  have hzk : (setDomainColimitEquivUnion X hmono z).1 ∈ X k := hmono hk hk₀
  simp [setDomainColimitRestrictOption, setUnionRestrictOption, hzk]

end DirectedSetDomainColimit

end InfoGeometry.Canonical.DirectedDomainColimitProjections
