/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.Vertex.Basic
import Mathlib.Algebra.Colimit.Module
import Mathlib.Tactic

/-!
# Constructive `VertexAlgebra` and `ConformalVertexAlgebra` on Categorical `Module.DirectLimit`

Upgrades finite-stage vertex algebras `(V i, i : ι)` over any directed poset `(ι, ≤)` with
structure-preserving bonding maps `f i j h : V i →ₗ[k] V j` directly to genuine Mathlib
instances on the categorical colimit `Module.DirectLimit V (fun i j h => f i j h)`:

1. **Colimit Operations**:
   Constructs `directLimitVacuum`, `directLimitTranslation`, and `directLimitMode r` via
   `Module.DirectLimit.lift`, independent of stage representative (`directLimitVacuum_eq_of`,
   `directLimitTranslation_of`, `directLimitMode_of`).
2. **`VertexAlgebra` Instance (`directLimitVertexAlgebra`)**:
   Verifies all axioms (`truncation`, `vacuum_mode_negOne`, `vacuum_mode_of_ne_negOne`,
   `creation`, `creation_of_nonneg`, `translation_vacuum`, `translation_commutator`,
   `translation_derivative`, and the finite-cutoff `borcherds` identity) by pulling arbitrary
   elements `(a, b, c)` of `Module.DirectLimit` back to a common stage `m : ι`.
3. **`ConformalVertexAlgebra` Instance (`directLimitConformalVertexAlgebra`)**:
   Lifts stagewise `conformalVector` and Virasoro modes `L n` with common central charge `c`
   and verifies the full Virasoro Lie relation on the categorical direct limit.
-/

noncomputable section

namespace InfoGeometry.Canonical.VertexAlgebraDirectLimitConstruction

open scoped BigOperators
open InfoGeometry.Algebra.Vertex
open InfoGeometry.Algebra.FiniteSpin

section DirectLimitVertex

private lemma exists_common_stage_three
    {k : Type*} [Field k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    (a b c : Module.DirectLimit V (fun i j h => f i j h)) :
    ∃ m : ι, ∃ (x y z : V m),
      Module.DirectLimit.of k ι V (fun i j h => f i j h) m x = a ∧
      Module.DirectLimit.of k ι V (fun i j h => f i j h) m y = b ∧
      Module.DirectLimit.of k ι V (fun i j h => f i j h) m z = c := by
  obtain ⟨i, x₀, y₀, hx, hy⟩ := Module.DirectLimit.exists_of₂ a b
  obtain ⟨j, z₀, hz⟩ := Module.DirectLimit.exists_of c
  obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
  refine ⟨m, f i m him x₀, f i m him y₀, f j m hjm z₀, ?_, ?_, ?_⟩
  · rw [Module.DirectLimit.of_f]; exact hx
  · rw [Module.DirectLimit.of_f]; exact hy
  · rw [Module.DirectLimit.of_f]; exact hz

/-- Distinguished vacuum vector in `Module.DirectLimit V f`. -/
def directLimitVacuum
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j) :
    Module.DirectLimit V (fun i j h => f i j h) :=
  Module.DirectLimit.of k ι V (fun i j h => f i j h) (Classical.arbitrary ι)
    (VertexAlgebra.vacuum (k := k) (V := V (Classical.arbitrary ι)))

/-- The direct-limit vacuum agrees with the image of every stage's vacuum vector. -/
theorem directLimitVacuum_eq_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    (hf_vac : ∀ i j (h : i ≤ j),
      f i j h (VertexAlgebra.vacuum (k := k) (V := V i)) =
        VertexAlgebra.vacuum (k := k) (V := V j))
    (i : ι) :
    directLimitVacuum V f =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) i
        (VertexAlgebra.vacuum (k := k) (V := V i)) := by
  obtain ⟨m, him, hjm⟩ := exists_ge_ge (Classical.arbitrary ι) i
  dsimp [directLimitVacuum]
  rw [← Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
        (hij := him),
    hf_vac _ m him, ← hf_vac i m hjm,
    Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
      (hij := hjm)]

/-- Translation endomorphism induced on `Module.DirectLimit V f`. -/
def directLimitTranslation
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
      f i j h (VertexAlgebra.translation (k := k) x) =
        VertexAlgebra.translation (k := k) (f i j h x)) :
    Module.DirectLimit V (fun i j h => f i j h) →ₗ[k]
      Module.DirectLimit V (fun i j h => f i j h) :=
  Module.DirectLimit.lift k ι V (fun i j h => f i j h)
    (fun i =>
      (Module.DirectLimit.of k ι V (fun a b h => f a b h) i).comp
        (VertexAlgebra.translation (k := k) (V := V i)))
    (by
      intro i j hij x
      rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hf_trans i j hij x,
        Module.DirectLimit.of_f])

@[simp]
theorem directLimitTranslation_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
      f i j h (VertexAlgebra.translation (k := k) x) =
        VertexAlgebra.translation (k := k) (f i j h x))
    (i : ι) (x : V i) :
    directLimitTranslation V f hf_trans
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x) =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) i
        (VertexAlgebra.translation (k := k) x) :=
  Module.DirectLimit.lift_of _ _ x

private theorem mode_common_indep
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (r : ℤ) {i j m₁ m₂ : ι}
    (hi₁ : i ≤ m₁) (hj₁ : j ≤ m₁) (hi₂ : i ≤ m₂) (hj₂ : j ≤ m₂) (x : V i) (y : V j) :
    Module.DirectLimit.of k ι V (fun a b h => f a b h) m₁
        (VertexAlgebra.mode (k := k) r (f i m₁ hi₁ x) (f j m₁ hj₁ y)) =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) m₂
        (VertexAlgebra.mode (k := k) r (f i m₂ hi₂ x) (f j m₂ hj₂ y)) := by
  obtain ⟨u, hm₁u, hm₂u⟩ := exists_ge_ge m₁ m₂
  rw [← Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
        (hij := hm₁u),
    hf_mode m₁ u hm₁u,
    ← Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
      (hij := hm₂u),
    hf_mode m₂ u hm₂u,
    DirectedSystem.map_map (f := fun a b h => f a b h),
    DirectedSystem.map_map (f := fun a b h => f a b h),
    DirectedSystem.map_map (f := fun a b h => f a b h),
    DirectedSystem.map_map (f := fun a b h => f a b h)]

private def directLimitModeAtStage
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (r : ℤ) (i : ι) (x : V i) :
    Module.DirectLimit V (fun a b h => f a b h) →ₗ[k]
      Module.DirectLimit V (fun a b h => f a b h) :=
  Module.DirectLimit.lift k ι V (fun a b h => f a b h)
    (fun j =>
      let m := Classical.choose (exists_ge_ge i j)
      let hm : i ≤ m ∧ j ≤ m := Classical.choose_spec (exists_ge_ge i j)
      (Module.DirectLimit.of k ι V (fun a b h => f a b h) m).comp
        ((VertexAlgebra.mode (k := k) (V := V m) r (f i m hm.1 x)).comp (f j m hm.2)))
    (by
      intro j₁ j₂ hj₁₂ y
      dsimp only [LinearMap.comp_apply]
      set hm₁ := Classical.choose_spec (exists_ge_ge i j₁)
      set hm₂ := Classical.choose_spec (exists_ge_ge i j₂)
      rw [DirectedSystem.map_map (f := fun a b h => f a b h)]
      exact (mode_common_indep V f hf_mode r hm₁.1 hm₁.2 hm₂.1 (le_trans hj₁₂ hm₂.2) x y).symm)

private theorem directLimitModeAtStage_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (r : ℤ) {i j m : ι}
    (him : i ≤ m) (hjm : j ≤ m) (x : V i) (y : V j) :
    directLimitModeAtStage V f hf_mode r i x
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) j y) =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) m
        (VertexAlgebra.mode (k := k) r (f i m him x) (f j m hjm y)) := by
  dsimp [directLimitModeAtStage]
  rw [Module.DirectLimit.lift_of]
  dsimp only [LinearMap.comp_apply]
  exact mode_common_indep V f hf_mode r _ _ him hjm x y

private def directLimitModeAtStageLin
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (r : ℤ) (i : ι) :
    V i →ₗ[k]
      (Module.DirectLimit V (fun a b h => f a b h) →ₗ[k]
        Module.DirectLimit V (fun a b h => f a b h)) where
  toFun := directLimitModeAtStage V f hf_mode r i
  map_add' x₁ x₂ := by
    apply Module.DirectLimit.hom_ext
    intro j
    ext y
    obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    rw [directLimitModeAtStage_of V f hf_mode r him hjm (x₁ + x₂) y,
      directLimitModeAtStage_of V f hf_mode r him hjm x₁ y,
      directLimitModeAtStage_of V f hf_mode r him hjm x₂ y,
      map_add, map_add, LinearMap.add_apply, map_add]
  map_smul' c x := by
    apply Module.DirectLimit.hom_ext
    intro j
    ext y
    obtain ⟨m, him, hjm⟩ := exists_ge_ge i j
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply]
    rw [directLimitModeAtStage_of V f hf_mode r him hjm (c • x) y,
      directLimitModeAtStage_of V f hf_mode r him hjm x y,
      map_smul, map_smul, LinearMap.smul_apply, map_smul]

/-- Bilinear `n`-th vertex mode operation on `Module.DirectLimit V f`. -/
def directLimitMode
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y)) :
    Mode (k := k) (V := Module.DirectLimit V (fun a b h => f a b h)) := fun r =>
  Module.DirectLimit.lift k ι V (fun a b h => f a b h)
    (directLimitModeAtStageLin V f hf_mode r)
    (by
      intro i₁ i₂ hi₁₂ x
      apply Module.DirectLimit.hom_ext
      intro j
      ext y
      obtain ⟨m, hi₂m, hjm⟩ := exists_ge_ge i₂ j
      dsimp only [LinearMap.comp_apply, directLimitModeAtStageLin, LinearMap.coe_mk,
        AddHom.coe_mk]
      rw [directLimitModeAtStage_of V f hf_mode r hi₂m hjm (f i₁ i₂ hi₁₂ x) y,
        directLimitModeAtStage_of V f hf_mode r (le_trans hi₁₂ hi₂m) hjm x y,
        DirectedSystem.map_map (f := fun a b h => f a b h)])

@[simp]
theorem directLimitMode_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (r : ℤ) (i : ι) (x y : V i) :
    directLimitMode V f hf_mode r
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x)
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i y) =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) i
        (VertexAlgebra.mode (k := k) r x y) := by
  dsimp [directLimitMode]
  rw [Module.DirectLimit.lift_of]
  change directLimitModeAtStage V f hf_mode r i x
      (Module.DirectLimit.of k ι V (fun a b h => f a b h) i y) = _
  rw [directLimitModeAtStage_of V f hf_mode r (le_refl i) (le_refl i) x y]
  rw [DirectedSystem.map_self (f := fun a b h => f a b h),
    DirectedSystem.map_self (f := fun a b h => f a b h)]

/-- **Constructive Categorical `VertexAlgebra` Instance on `Module.DirectLimit`:**
Verifies all vertex algebra axioms (truncation, vacuum, creation, translation, and finite-cutoff
Borcherds identity) directly on `Module.DirectLimit V f`. -/
@[instance_reducible]
def directLimitVertexAlgebra
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, VertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_vac : ∀ i j (h : i ≤ j),
      f i j h (VertexAlgebra.vacuum (k := k) (V := V i)) =
        VertexAlgebra.vacuum (k := k) (V := V j))
    (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
      f i j h (VertexAlgebra.translation (k := k) x) =
        VertexAlgebra.translation (k := k) (f i j h x))
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y)) :
    VertexAlgebra k (Module.DirectLimit V (fun a b h => f a b h)) where
  vacuum := directLimitVacuum V f
  translation := directLimitTranslation V f hf_trans
  mode := directLimitMode V f hf_mode
  truncation a b := by
    obtain ⟨m, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ a b
    obtain ⟨N, hN⟩ := VertexAlgebra.truncation (k := k) x y
    refine ⟨N, fun n hn => ?_⟩
    rw [directLimitMode_of V f hf_mode n m, hN n hn, map_zero]
  vacuum_mode_negOne a := by
    obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of a
    rw [directLimitVacuum_eq_of V f hf_vac m,
      directLimitMode_of V f hf_mode (-1) m,
      VertexAlgebra.vacuum_mode_negOne]
  vacuum_mode_of_ne_negOne n hn a := by
    obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of a
    rw [directLimitVacuum_eq_of V f hf_vac m,
      directLimitMode_of V f hf_mode n m,
      VertexAlgebra.vacuum_mode_of_ne_negOne n hn x, map_zero]
  creation a := by
    obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of a
    rw [directLimitVacuum_eq_of V f hf_vac m,
      directLimitMode_of V f hf_mode (-1) m,
      VertexAlgebra.creation]
  creation_of_nonneg n hn a := by
    obtain ⟨m, x, rfl⟩ := Module.DirectLimit.exists_of a
    rw [directLimitVacuum_eq_of V f hf_vac m,
      directLimitMode_of V f hf_mode n m,
      VertexAlgebra.creation_of_nonneg n hn x, map_zero]
  translation_vacuum := by
    dsimp [directLimitVacuum]
    rw [directLimitTranslation_of V f hf_trans,
      VertexAlgebra.translation_vacuum, map_zero]
  translation_commutator n a b := by
    obtain ⟨m, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ a b
    rw [directLimitMode_of V f hf_mode, directLimitTranslation_of V f hf_trans,
      directLimitTranslation_of V f hf_trans, directLimitMode_of V f hf_mode,
      directLimitTranslation_of V f hf_trans, directLimitMode_of V f hf_mode,
      ← map_sub, VertexAlgebra.translation_commutator]
  translation_derivative n a b := by
    obtain ⟨m, x, y, rfl, rfl⟩ := Module.DirectLimit.exists_of₂ a b
    rw [directLimitTranslation_of V f hf_trans,
      directLimitMode_of V f hf_mode,
      directLimitMode_of V f hf_mode,
      VertexAlgebra.translation_derivative, map_smul]
  borcherds p q ell a b c := by
    obtain ⟨m, x, y, z, rfl, rfl, rfl⟩ := exists_common_stage_three V f a b c
    obtain ⟨N, hN_pos, hN_zero, hN_sum⟩ := VertexAlgebra.borcherds (k := k) p q ell x y z
    have hLterm : ∀ i : ℕ,
        borcherdsLhsTerm (directLimitMode V f hf_mode) p q ell
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m x)
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m y)
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m z) i =
        Module.DirectLimit.of k ι V (fun a b h => f a b h) m
          (borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) := by
      intro i
      dsimp [borcherdsLhsTerm]
      rw [directLimitMode_of V f hf_mode, directLimitMode_of V f hf_mode, map_smul]
    have hRterm : ∀ i : ℕ,
        borcherdsRhsTerm (directLimitMode V f hf_mode) p q ell
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m x)
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m y)
          (Module.DirectLimit.of k ι V (fun a b h => f a b h) m z) i =
        Module.DirectLimit.of k ι V (fun a b h => f a b h) m
          (borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) := by
      intro i
      dsimp [borcherdsRhsTerm]
      rw [directLimitMode_of V f hf_mode, directLimitMode_of V f hf_mode,
        directLimitMode_of V f hf_mode, directLimitMode_of V f hf_mode,
        ← map_smul, ← map_sub, ← map_smul]
    refine ⟨N, hN_pos, ?_, ?_⟩
    · intro i hi
      rw [hLterm i, hRterm i, (hN_zero i hi).1, (hN_zero i hi).2, map_zero]
      exact ⟨rfl, rfl⟩
    · calc
        ∑ i ∈ Finset.range N,
            borcherdsLhsTerm (directLimitMode V f hf_mode) p q ell
              (Module.DirectLimit.of k ι V (fun a b h => f a b h) m x)
              (Module.DirectLimit.of k ι V (fun a b h => f a b h) m y)
              (Module.DirectLimit.of k ι V (fun a b h => f a b h) m z) i =
            ∑ i ∈ Finset.range N,
              Module.DirectLimit.of k ι V (fun a b h => f a b h) m
                (borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) := by
          refine Finset.sum_congr rfl fun i _ => hLterm i
        _ = Module.DirectLimit.of k ι V (fun a b h => f a b h) m
              (∑ i ∈ Finset.range N,
                borcherdsLhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) :=
          (map_sum _ _ _).symm
        _ = Module.DirectLimit.of k ι V (fun a b h => f a b h) m
              (∑ i ∈ Finset.range N,
                borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) := by
          rw [hN_sum]
        _ = ∑ i ∈ Finset.range N,
              Module.DirectLimit.of k ι V (fun a b h => f a b h) m
                (borcherdsRhsTerm (VertexAlgebra.mode (k := k) (V := V m)) p q ell x y z i) :=
          map_sum _ _ _
        _ = ∑ i ∈ Finset.range N,
              borcherdsRhsTerm (directLimitMode V f hf_mode) p q ell
                (Module.DirectLimit.of k ι V (fun a b h => f a b h) m x)
                (Module.DirectLimit.of k ι V (fun a b h => f a b h) m y)
                (Module.DirectLimit.of k ι V (fun a b h => f a b h) m z) i := by
          refine Finset.sum_congr rfl fun i _ => (hRterm i).symm

end DirectLimitVertex

section DirectLimitConformalVertex

/-- Distinguished conformal vector in `Module.DirectLimit V f`. -/
def directLimitConformalVector
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, ConformalVertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j) :
    Module.DirectLimit V (fun a b h => f a b h) :=
  Module.DirectLimit.of k ι V (fun a b h => f a b h) (Classical.arbitrary ι)
    (ConformalVertexAlgebra.conformalVector (k := k) (V := V (Classical.arbitrary ι)))

theorem directLimitConformalVector_eq_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, ConformalVertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    (hf_conf : ∀ i j (h : i ≤ j),
      f i j h (ConformalVertexAlgebra.conformalVector (k := k) (V := V i)) =
        ConformalVertexAlgebra.conformalVector (k := k) (V := V j))
    (i : ι) :
    directLimitConformalVector V f =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) i
        (ConformalVertexAlgebra.conformalVector (k := k) (V := V i)) := by
  obtain ⟨m, him, hjm⟩ := exists_ge_ge (Classical.arbitrary ι) i
  dsimp [directLimitConformalVector]
  rw [← Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
        (hij := him),
    hf_conf _ m him, ← hf_conf i m hjm,
    Module.DirectLimit.of_f (R := k) (ι := ι) (G := V) (f := fun a b h => f a b h)
      (hij := hjm)]

/-- Virasoro operator `L n` induced on `Module.DirectLimit V f`. -/
def directLimitL
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, ConformalVertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (n : ℤ) :
    Module.DirectLimit V (fun a b h => f a b h) →ₗ[k]
      Module.DirectLimit V (fun a b h => f a b h) :=
  directLimitMode V f hf_mode (n + 1) (directLimitConformalVector V f)

@[simp]
theorem directLimitL_of
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, ConformalVertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (hf_conf : ∀ i j (h : i ≤ j),
      f i j h (ConformalVertexAlgebra.conformalVector (k := k) (V := V i)) =
        ConformalVertexAlgebra.conformalVector (k := k) (V := V j))
    (n : ℤ) (i : ι) (x : V i) :
    directLimitL V f hf_mode n
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x) =
      Module.DirectLimit.of k ι V (fun a b h => f a b h) i
        (ConformalVertexAlgebra.L (k := k) n x) := by
  dsimp [directLimitL]
  rw [directLimitConformalVector_eq_of V f hf_conf i, directLimitMode_of V f hf_mode,
    ← ConformalVertexAlgebra.L_eq_mode (k := k) (V := V i) n]

/-- **Constructive Categorical `ConformalVertexAlgebra` Instance on `Module.DirectLimit`:**
Establishes `ConformalVertexAlgebra k (Module.DirectLimit V f)` including the full Virasoro
commutator identity with central charge `c`. -/
@[instance_reducible]
def directLimitConformalVertexAlgebra
    {k : Type*} [Field k] [CharZero k]
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    [∀ i, ConformalVertexAlgebra k (V i)]
    (f : ∀ i j, i ≤ j → V i →ₗ[k] V j)
    [DirectedSystem V (fun i j h => f i j h)]
    (hf_vac : ∀ i j (h : i ≤ j),
      f i j h (VertexAlgebra.vacuum (k := k) (V := V i)) =
        VertexAlgebra.vacuum (k := k) (V := V j))
    (hf_trans : ∀ i j (h : i ≤ j) (x : V i),
      f i j h (VertexAlgebra.translation (k := k) x) =
        VertexAlgebra.translation (k := k) (f i j h x))
    (hf_mode : ∀ i j (h : i ≤ j) (r : ℤ) (x y : V i),
      f i j h (VertexAlgebra.mode (k := k) r x y) =
        VertexAlgebra.mode (k := k) r (f i j h x) (f i j h y))
    (c : k) (hc : ∀ i, ConformalVertexAlgebra.centralCharge (k := k) (V := V i) = c)
    (hf_conf : ∀ i j (h : i ≤ j),
      f i j h (ConformalVertexAlgebra.conformalVector (k := k) (V := V i)) =
        ConformalVertexAlgebra.conformalVector (k := k) (V := V j)) :
    ConformalVertexAlgebra k (Module.DirectLimit V (fun a b h => f a b h)) := by
  let va : VertexAlgebra k (Module.DirectLimit V (fun a b h => f a b h)) :=
    directLimitVertexAlgebra V f hf_vac hf_trans hf_mode
  refine
    { toVertexAlgebra := va
      conformalVector := directLimitConformalVector V f
      centralCharge := c
      L := fun n => va.mode (n + 1) (directLimitConformalVector V f)
      L_eq_mode := fun _ => rfl
      L_negOne_eq_translation := ?_
      virasoro := ?_ }
  · apply Module.DirectLimit.hom_ext
    intro i
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    change directLimitL V f hf_mode (-1)
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x) =
      directLimitTranslation V f hf_trans
        (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x)
    rw [directLimitL_of V f hf_mode hf_conf (-1) i x,
      directLimitTranslation_of V f hf_trans i x,
      ConformalVertexAlgebra.L_negOne_eq_translation]
  · intro m n
    apply Module.DirectLimit.hom_ext
    intro i
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      LinearMap.add_apply, LinearMap.smul_apply]
    change directLimitL V f hf_mode m
          (directLimitL V f hf_mode n
            (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x)) -
        directLimitL V f hf_mode n
          (directLimitL V f hf_mode m
            (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x)) =
      ((m - n : ℤ) : k) •
          directLimitL V f hf_mode (m + n)
            (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x) +
        (if m + n = 0 then
          ((((m : k) ^ 3 - (m : k)) * c / 12) •
            (LinearMap.id : Module.DirectLimit V (fun a b h => f a b h) →ₗ[k]
              Module.DirectLimit V (fun a b h => f a b h)))
        else 0) (Module.DirectLimit.of k ι V (fun a b h => f a b h) i x)
    rw [directLimitL_of V f hf_mode hf_conf n i x,
      directLimitL_of V f hf_mode hf_conf m i,
      directLimitL_of V f hf_mode hf_conf m i x,
      directLimitL_of V f hf_mode hf_conf n i,
      directLimitL_of V f hf_mode hf_conf (m + n) i x,
      ← map_sub]
    have hv := LinearMap.congr_fun (ConformalVertexAlgebra.virasoro (k := k) (V := V i) m n) x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.add_apply,
      LinearMap.smul_apply] at hv
    rw [hv, hc i]
    by_cases hmn : m + n = 0
    · simp only [hmn, ↓reduceIte, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]
    · simp only [hmn, ↓reduceIte, LinearMap.zero_apply, add_zero, map_smul]

end DirectLimitConformalVertex

section AuditWitness

/-- Reuses the noncommutativity witness on `Mat2C` from `InfoGeometry.Algebra.Vertex.Basic`. -/
theorem vertex_mat2c_noncomm_witness : ∃ x y : Mat2C, x * y ≠ y * x :=
  exists_noncomm_pair

end AuditWitness

end InfoGeometry.Canonical.VertexAlgebraDirectLimitConstruction
