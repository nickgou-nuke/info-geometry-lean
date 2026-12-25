/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
set_option autoImplicit false

/-!
# UHF Inductive Colimit Boundary

This module promotes the audited diagonal-MASA/cylinder part of
`external_refs/auto/proofs/UHFInductiveColimit.lean` into the owned
`InfoGeometry` namespace.

## Proof Boundary Audit

Closed finite layer:
* binary words as finite Cantor prefixes;
* the diagonal successor embedding `f ↦ f ∘ prefixSucc`;
* preservation of `0`, `1`, addition, and multiplication;
* injectivity of the successor embedding;
* compatibility of finite-cylinder observables with successor embeddings;
* finite constant observables as compatible cylinder functions.

Deliberately not claimed here:
* a C*-completion of the full UHF algebra;
* a topology or measure on Cantor space;
* a spectral theorem for the diagonal MASA;
* any KMS, thermodynamic, zeta, or holographic interpretation.

The point of the file is the finite algebraic colimit skeleton only.
-/

noncomputable section

namespace InfoGeometry.Canonical.UHFInductiveColimitBoundary

/-- Binary words of length `n`. -/
abbrev BitWord (n : ℕ) : Type :=
  Fin n → Bool

/-- Diagonal finite-dimensional algebra at stage `n`. -/
abbrev DiagAlg (n : ℕ) : Type :=
  BitWord n → ℂ

/-- Cantor boundary carrier for the diagonal cylinder model. -/
abbrev CantorBoundary : Type :=
  ℕ → Bool

/-- Prefix a word of length `n + 1` down to length `n`. -/
def prefixSucc (n : ℕ) (w : BitWord (n + 1)) : BitWord n :=
  fun i => w ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self n)⟩

/-- Diagonal successor embedding: duplicate over the newly added bit. -/
def diagEmbedSucc (n : ℕ) : DiagAlg n → DiagAlg (n + 1) :=
  fun f w => f (prefixSucc n w)

theorem diagEmbedSucc_apply (n : ℕ) (f : DiagAlg n) (w : BitWord (n + 1)) :
    diagEmbedSucc n f w = f (prefixSucc n w) := rfl

theorem diagEmbedSucc_add (n : ℕ) (f g : DiagAlg n) :
    diagEmbedSucc n (f + g) = diagEmbedSucc n f + diagEmbedSucc n g := by
  ext w
  rfl

theorem diagEmbedSucc_mul (n : ℕ) (f g : DiagAlg n) :
    diagEmbedSucc n (f * g) = diagEmbedSucc n f * diagEmbedSucc n g := by
  ext w
  rfl

theorem diagEmbedSucc_one (n : ℕ) :
    diagEmbedSucc n 1 = (1 : DiagAlg (n + 1)) := by
  ext w
  rfl

theorem diagEmbedSucc_zero (n : ℕ) :
    diagEmbedSucc n 0 = (0 : DiagAlg (n + 1)) := by
  ext w
  rfl

/-- Extend a word by one bit. -/
def extendSucc (n : ℕ) (w : BitWord n) (b : Bool) : BitWord (n + 1) :=
  fun i => if h : i.1 < n then w ⟨i.1, h⟩ else b

theorem prefixSucc_extendSucc (n : ℕ) (w : BitWord n) (b : Bool) :
    prefixSucc n (extendSucc n w b) = w := by
  ext i
  simp [prefixSucc, extendSucc, i.2]

/-- The diagonal successor embedding is injective. -/
theorem diagEmbedSucc_injective (n : ℕ) :
    Function.Injective (diagEmbedSucc n) := by
  intro f g hfg
  ext w
  have happ := congrFun hfg (extendSucc n w false)
  simpa [diagEmbedSucc_apply, prefixSucc_extendSucc] using happ

/-- Restrict a boundary point to its first `n` bits. -/
def boundaryPrefix (n : ℕ) (b : CantorBoundary) : BitWord n :=
  fun i => b i.1

/-- Finite-cylinder realization of a stage-`n` diagonal observable. -/
def cylinder (n : ℕ) (f : DiagAlg n) : CantorBoundary → ℂ :=
  fun b => f (boundaryPrefix n b)

theorem cylinder_apply (n : ℕ) (f : DiagAlg n) (b : CantorBoundary) :
    cylinder n f b = f (boundaryPrefix n b) := rfl

theorem boundaryPrefix_succ_eq_prefixSucc (n : ℕ) (b : CantorBoundary) :
    prefixSucc n (boundaryPrefix (n + 1) b) = boundaryPrefix n b := by
  ext i
  rfl

/-- Cylinder maps are compatible with the diagonal successor embeddings. -/
theorem cylinder_compatible_succ (n : ℕ) (f : DiagAlg n) :
    cylinder (n + 1) (diagEmbedSucc n f) = cylinder n f := by
  ext b
  simp [cylinder, diagEmbedSucc, boundaryPrefix_succ_eq_prefixSucc]

theorem cylinder_add (n : ℕ) (f g : DiagAlg n) :
    cylinder n (f + g) = cylinder n f + cylinder n g := by
  ext b
  rfl

theorem cylinder_mul (n : ℕ) (f g : DiagAlg n) :
    cylinder n (f * g) = cylinder n f * cylinder n g := by
  ext b
  rfl

theorem cylinder_one (n : ℕ) :
    cylinder n 1 = (1 : CantorBoundary → ℂ) := by
  ext b
  rfl

/-- Finite-cylinder functions: the concrete algebraic diagonal colimit carrier. -/
def CylinderColimit : Set (CantorBoundary → ℂ) :=
  Set.range (fun p : Sigma DiagAlg => cylinder p.1 p.2)

/-- A boundary observable depends on its first `n` bits when its value is
determined by the length-`n` prefix. -/
def DependsOnPrefix (n : ℕ) (g : CantorBoundary → ℂ) : Prop :=
  ∀ ⦃x y : CantorBoundary⦄,
    boundaryPrefix n x = boundaryPrefix n y → g x = g y

/-- Extend a finite prefix to a boundary point by filling the remaining bits
with `false`. -/
def boundaryFromPrefix (n : ℕ) (w : BitWord n) : CantorBoundary :=
  fun k => if hk : k < n then w ⟨k, hk⟩ else false

@[simp] theorem boundaryPrefix_boundaryFromPrefix (n : ℕ) (w : BitWord n) :
    boundaryPrefix n (boundaryFromPrefix n w) = w := by
  funext i
  simp [boundaryPrefix, boundaryFromPrefix, i.isLt]

/-- The finite-cylinder image consists exactly of observables determined by
some finite prefix. This identifies the concrete diagonal colimit image; it
does not identify that algebra with the boundary space itself. -/
theorem mem_cylinderColimit_iff_dependsOnPrefix (g : CantorBoundary → ℂ) :
    g ∈ CylinderColimit ↔ ∃ n, DependsOnPrefix n g := by
  constructor
  · rintro ⟨⟨n, f⟩, rfl⟩
    refine ⟨n, ?_⟩
    intro x y hxy
    simp [cylinder, hxy]
  · rintro ⟨n, hg⟩
    let f : DiagAlg n := fun w => g (boundaryFromPrefix n w)
    refine ⟨⟨n, f⟩, ?_⟩
    funext x
    change cylinder n f x = g x
    change g (boundaryFromPrefix n (boundaryPrefix n x)) = g x
    apply hg
    simp

/-- Indicator of the single all-zero boundary point. -/
noncomputable def allZeroSequenceIndicator (x : CantorBoundary) : ℂ := by
  classical
  exact if ∀ k, x k = false then 1 else 0

/-- The finite-cylinder image is a proper subset of all functions on the
Cantor boundary: the indicator of the all-zero sequence depends on infinitely
many coordinates. -/
theorem allZeroSequenceIndicator_not_mem_cylinderColimit :
    allZeroSequenceIndicator ∉ CylinderColimit := by
  classical
  intro hmem
  obtain ⟨n, hdep⟩ := (mem_cylinderColimit_iff_dependsOnPrefix
    allZeroSequenceIndicator).mp hmem
  let zeroes : CantorBoundary := fun _ => false
  let firstOne (n : ℕ) : CantorBoundary := fun k => if k = n then true else false
  have hprefix : boundaryPrefix n zeroes = boundaryPrefix n (firstOne n) := by
    ext i
    have hi : i.val ≠ n := by omega
    simp [boundaryPrefix, firstOne, zeroes, hi]
  have hallZero : ∀ k, zeroes k = false := by
    intro k
    rfl
  have hnotAllZero : ¬ ∀ k, firstOne n k = false := by
    intro h
    have hn := h n
    simp [firstOne] at hn
  have heq := hdep hprefix
  have hzero : allZeroSequenceIndicator zeroes = 1 := by
    simp [allZeroSequenceIndicator, hallZero]
  have hone : allZeroSequenceIndicator (firstOne n) = 0 := by
    simp [allZeroSequenceIndicator, hnotAllZero]
  rw [hzero, hone] at heq
  norm_num at heq

theorem cylinder_mem_colimit (n : ℕ) (f : DiagAlg n) :
    cylinder n f ∈ CylinderColimit := by
  exact ⟨⟨n, f⟩, rfl⟩

theorem embedded_cylinder_mem_colimit (n : ℕ) (f : DiagAlg n) :
    cylinder (n + 1) (diagEmbedSucc n f) ∈ CylinderColimit := by
  exact cylinder_mem_colimit (n + 1) (diagEmbedSucc n f)

theorem embedded_cylinder_same_point (n : ℕ) (f : DiagAlg n) :
    cylinder (n + 1) (diagEmbedSucc n f) = cylinder n f := by
  exact cylinder_compatible_succ n f

/-- Constant diagonal observable at a finite stage. -/
def constantStageObservable (n : ℕ) (z : ℂ) : DiagAlg n :=
  fun _ => z

theorem constantStageObservable_embed (n : ℕ) (z : ℂ) :
    diagEmbedSucc n (constantStageObservable n z) =
      constantStageObservable (n + 1) z := by
  ext w
  rfl

theorem constant_cylinder_compatible (n : ℕ) (z : ℂ) :
    cylinder (n + 1) (diagEmbedSucc n (constantStageObservable n z)) =
      cylinder n (constantStageObservable n z) := by
  exact cylinder_compatible_succ n (constantStageObservable n z)

/--
Consolidated diagonal UHF/MASA colimit package: successor embeddings preserve
algebra operations, are injective, and finite constants define compatible
cylinder observables in the algebraic colimit carrier.
-/
theorem diagonal_uhf_colimit_synthesis :
    (∀ n : ℕ, Function.Injective (diagEmbedSucc n)) ∧
    (∀ n : ℕ, ∀ f g : DiagAlg n,
      diagEmbedSucc n (f + g) = diagEmbedSucc n f + diagEmbedSucc n g) ∧
    (∀ n : ℕ, ∀ f g : DiagAlg n,
      diagEmbedSucc n (f * g) = diagEmbedSucc n f * diagEmbedSucc n g) ∧
    (∀ n : ℕ, diagEmbedSucc n 1 = (1 : DiagAlg (n + 1))) ∧
    (∀ n : ℕ, ∀ f : DiagAlg n,
      cylinder (n + 1) (diagEmbedSucc n f) = cylinder n f) ∧
    (∀ n : ℕ, ∀ z : ℂ,
      diagEmbedSucc n (constantStageObservable n z) =
        constantStageObservable (n + 1) z) ∧
    (∀ n : ℕ, ∀ f : DiagAlg n, cylinder n f ∈ CylinderColimit) := by
  exact ⟨diagEmbedSucc_injective,
    diagEmbedSucc_add,
    diagEmbedSucc_mul,
    diagEmbedSucc_one,
    cylinder_compatible_succ,
    constantStageObservable_embed,
    cylinder_mem_colimit⟩

/-- Ring-homomorphism form of the diagonal successor embedding. -/
def diagEmbedSuccRingHom (n : ℕ) : DiagAlg n →+* DiagAlg (n + 1) where
  toFun := diagEmbedSucc n
  map_one' := diagEmbedSucc_one n
  map_mul' := diagEmbedSucc_mul n
  map_zero' := diagEmbedSucc_zero n
  map_add' := diagEmbedSucc_add n

/-- The diagonal tower transition map for `m ≤ n`, iterating the successor embedding. -/
def diagRingMapLE {m n : ℕ} (h : m ≤ n) : DiagAlg m →+* DiagAlg n :=
  InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.bondMap
    (fun n => diagEmbedSuccRingHom n) m n h

theorem diagRingMapLE_refl (n : ℕ) :
    diagRingMapLE (Nat.le.refl (n := n)) = RingHom.id _ :=
  InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.bondMap_refl _ n

theorem diagRingMapLE_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    diagRingMapLE (hij.trans hjk) = (diagRingMapLE hjk).comp (diagRingMapLE hij) := by
  refine DFunLike.ext _ _ fun f => ?_
  rw [RingHom.comp_apply]
  simp only [diagRingMapLE]
  exact InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.bondMap_apply_trans
    (fun n => diagEmbedSuccRingHom n) i j k hij hjk f

/-- Cylinder maps are compatible with the full tower transition maps. -/
theorem cylinder_compatible_le {m n : ℕ} (h : m ≤ n) (f : DiagAlg m) :
    cylinder n (diagRingMapLE h f) = cylinder m f := by
  refine Nat.le_induction (m := m)
    (motive := fun k hk => cylinder k (diagRingMapLE hk f) = cylinder m f) ?base ?succ n h
  case base => simp [diagRingMapLE, InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.bondMap_refl,
    RingHom.id_apply]
  case succ =>
    intro k hk ih
    have hstep : diagRingMapLE (Nat.le.step hk) f
        = diagEmbedSucc k (diagRingMapLE hk f) := by
      have hb := InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.bondMap_succ
        (fun n => diagEmbedSuccRingHom n) m k hk
      simp only [diagRingMapLE] at hb ⊢
      rw [hb, RingHom.comp_apply]
      rfl
    rw [hstep]
    show cylinder (k + 1) (diagEmbedSucc k (diagRingMapLE hk f)) = cylinder m f
    exact (cylinder_compatible_succ k (diagRingMapLE hk f)).trans ih

end InfoGeometry.Canonical.UHFInductiveColimitBoundary

end noncomputable section
