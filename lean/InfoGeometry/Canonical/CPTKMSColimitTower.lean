/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.TensorTowerColimit
import InfoGeometry.Canonical.TensorColimitExpectation
import InfoGeometry.Canonical.UHFInductiveColimitBoundary
import InfoGeometry.Canonical.KMSTraceColimit
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas

/-!
# CPT/KMS Colimit Tower Construction

This module connects the finite-stage normalized KMS trace readback layer
(`KMSTraceColimit.lean`) with the algebraic colimit sequence transport layer
(`TensorColimitExpectation.lean`) for the diagonal algebra tower.

Specifically, it establishes that the finite-stage normalized KMS states
form a compatible functional family, allowing the construction of the
limiting state on the infinite-dimensional direct-limit CAR/diagonal boundary algebra.
-/

noncomputable section

namespace InfoGeometry.Canonical.CPTKMSColimitTower

open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.KMSTraceColimit
open InfoGeometry.Canonical.TensorColimitExpectation
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas

/-- The diagonal successor embedding viewed as an algebra homomorphism over `ℂ`. -/
def diagBondAlg (n : ℕ) : DiagAlg n →ₐ[ℂ] DiagAlg (n + 1) where
  toFun := diagEmbedSucc n
  map_one' := diagEmbedSucc_one n
  map_mul' f g := diagEmbedSucc_mul n f g
  map_zero' := diagEmbedSucc_zero n
  map_add' f g := diagEmbedSucc_add n f g
  commutes' c := by
    ext w
    rfl

/-- The finite-stage normalized KMS trace viewed as a linear map over `ℂ`. -/
def normalizedTraceLinear (n : ℕ) : DiagAlg n →ₗ[ℂ] ℂ where
  toFun := normalizedTrace n
  map_add' f g := by
    dsimp [normalizedTrace]
    rw [Finset.sum_add_distrib, mul_add]
  map_smul' c f := by
    dsimp [normalizedTrace]
    rw [← Finset.mul_sum]
    ring

/-- The family of finite-stage KMS traces is algebraically compatible. -/
theorem kms_functional_family_compat (n : ℕ) (f : DiagAlg n) :
    normalizedTraceLinear (n + 1) (diagBondAlg n f) = normalizedTraceLinear n f := by
  change normalizedTrace (n + 1) (diagEmbedSucc n f) = normalizedTrace n f
  exact normalizedTrace_embed n f

/-- **Theorem: CPT/KMS Compatible Functional Family**
    The collection of normalized KMS traces at every finite stage n forms a compatible
    functional family over the diagonal algebra tower. -/
def kmsCompatibleFunctionalFamily : CompatibleFunctionalFamily (A := DiagAlg) diagBondAlg where
  omega n := normalizedTraceLinear n
  compatible n f := kms_functional_family_compat n f

/-- The cylinder map as an algebra homomorphism over `ℂ`. -/
noncomputable def cylinderAlg (n : ℕ) : DiagAlg n →ₐ[ℂ] (CantorBoundary → ℂ) where
  toFun := cylinder n
  map_one' := cylinder_one n
  map_mul' f g := cylinder_mul n f g
  map_zero' := by ext; rfl
  map_add' f g := cylinder_add n f g
  commutes' c := by ext; rfl

/-- **Theorem: MASA Inductive Limit Package**
    The diagonal algebra tower with successor embeddings and cylinder maps
    forms a valid algebraic tensor inductive limit carrier. -/
noncomputable def diagonalUHFInductiveLimit : TensorInductiveLimit (R := ℂ) (A := DiagAlg) diagBondAlg where
  AInf := CantorBoundary → ℂ
  instSemiring := inferInstance
  instAlgebra := inferInstance
  inj n := cylinderAlg n
  inj_compat n f := cylinder_compatible_succ n f

/-- The diagonal successor algebra map, viewed in the ring category used by
Mathlib's algebraic direct limit. -/
def diagBondRingHom (n : ℕ) : DiagAlg n →+* DiagAlg (n + 1) :=
  (diagBondAlg n).toRingHom

theorem normalizedTraceLinear_succ (n : ℕ) (f : DiagAlg n) :
    normalizedTraceLinear (n + 1) (diagBondAlg n f) =
      normalizedTraceLinear n f := by
  change normalizedTrace (n + 1) (diagEmbedSucc n f) = normalizedTrace n f
  exact normalizedTrace_embed n f

theorem normalizedTraceLinear_bondMap
    (m n : ℕ) (h : m ≤ n) (f : DiagAlg m) :
    normalizedTraceLinear n (bondMap diagBondRingHom m n h f) =
      normalizedTraceLinear m f := by
  induction h with
  | refl => simp [bondMap_refl]
  | @step n h ih =>
      rw [bondMap_succ]
      change normalizedTraceLinear (n + 1)
          (diagBondAlg n (bondMap diagBondRingHom m n h f)) = _
      rw [normalizedTraceLinear_succ, ih]

theorem cylinder_bondMap
    (m n : ℕ) (h : m ≤ n) (f : DiagAlg m) :
    cylinder n (bondMap diagBondRingHom m n h f) = cylinder m f := by
  induction h with
  | refl => simp [bondMap_refl]
  | @step n h ih =>
      rw [bondMap_succ]
      change cylinder (n + 1)
          (diagEmbedSucc n (bondMap diagBondRingHom m n h f)) = _
      rw [cylinder_compatible_succ, ih]

/-- Canonical finite-stage injection into Mathlib's direct limit of the
diagonal algebra tower. -/
def diagonalUHFInjection (n : ℕ) :
    DiagAlg n →+* DirectLimitSuperClosure diagBondRingHom :=
  directLimitOf diagBondRingHom n

private theorem directLimitOf_diag_algebraMap (n : ℕ) (c : ℂ) :
    directLimitOf diagBondRingHom n (algebraMap ℂ (DiagAlg n) c) =
      directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [← (diagBondAlg n).commutes c]
      calc
        directLimitOf diagBondRingHom (n + 1) (diagBondRingHom n (algebraMap ℂ (DiagAlg n) c)) =
            directLimitOf diagBondRingHom n (algebraMap ℂ (DiagAlg n) c) :=
          directLimitOf_bond diagBondRingHom n _
        _ = directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c) := ih

instance instAlgebraComplexDirectLimitDiag :
    Algebra ℂ (DirectLimitSuperClosure diagBondRingHom) :=
  RingHom.toAlgebra'
    ((directLimitOf diagBondRingHom 0).comp (algebraMap ℂ (DiagAlg 0))) (by
    intro c x
    rcases DirectLimit.exists_eq_mk
        (f := fun m n h => bondMap diagBondRingHom m n h) x with ⟨n, f, hx⟩
    rw [hx]
    change directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c) *
        directLimitOf diagBondRingHom n f =
      directLimitOf diagBondRingHom n f *
        directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c)
    rw [← directLimitOf_diag_algebraMap n c,
      ← map_mul (directLimitOf diagBondRingHom n),
      ← map_mul (directLimitOf diagBondRingHom n),
      Algebra.commutes])

/-- Diagonal stage embedding as a `ℂ`-algebra homomorphism. -/
def diagonalUHFStageAlgHom (n : ℕ) :
    DiagAlg n →ₐ[ℂ] DirectLimitSuperClosure diagBondRingHom where
  toRingHom := diagonalUHFInjection n
  commutes' c := directLimitOf_diag_algebraMap n c

private theorem cylinder_compatibleCone :
    CompatibleCone diagBondRingHom (fun n => (cylinderAlg n).toRingHom) := by
  intro n f
  change cylinder (n + 1) (diagEmbedSucc n f) = cylinder n f
  exact cylinder_compatible_succ n f

def diagonalUHFCylinder :
    DirectLimitSuperClosure diagBondRingHom →ₐ[ℂ] (CantorBoundary → ℂ) where
  toRingHom :=
    directLimitLift diagBondRingHom (fun n => (cylinderAlg n).toRingHom) cylinder_compatibleCone
  commutes' c := by
    change (directLimitLift diagBondRingHom (fun n => (cylinderAlg n).toRingHom)
      cylinder_compatibleCone) (directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c)) =
        algebraMap ℂ (CantorBoundary → ℂ) c
    rw [directLimitLift_of]
    exact (cylinderAlg 0).commutes c

@[simp] theorem diagonalUHFCylinder_injection (n : ℕ) (f : DiagAlg n) :
    diagonalUHFCylinder (diagonalUHFInjection n f) = cylinder n f := by
  change (directLimitLift diagBondRingHom (fun k => (cylinderAlg k).toRingHom)
    cylinder_compatibleCone) (directLimitOf diagBondRingHom n f) = cylinder n f
  exact directLimitLift_of diagBondRingHom _ cylinder_compatibleCone n f

def normalizedTraceLimit :
    DirectLimitSuperClosure diagBondRingHom →ₗ[ℂ] ℂ where
  toFun := DirectLimit.lift
    (fun m n h => bondMap diagBondRingHom m n h)
    (fun n f => normalizedTrace n f)
    (by
      intro m n h f
      exact (normalizedTraceLinear_bondMap m n h f).symm)
  map_add' x y := by
    induction x, y using DirectLimit.induction₂ with
    | _ n f g =>
        simp only [DirectLimit.add_def]
        exact (normalizedTraceLinear n).map_add f g
  map_smul' c x := by
    induction x using DirectLimit.induction with
    | _ n f =>
        change DirectLimit.lift _ _ _ (c • directLimitOf diagBondRingHom n f) =
          c • DirectLimit.lift _ _ _ (directLimitOf diagBondRingHom n f)
        have hmul :
            c • directLimitOf diagBondRingHom n f =
              directLimitOf diagBondRingHom n (c • f) := by
          rw [Algebra.smul_def, Algebra.smul_def]
          change directLimitOf diagBondRingHom 0 (algebraMap ℂ (DiagAlg 0) c) *
              directLimitOf diagBondRingHom n f =
            directLimitOf diagBondRingHom n (algebraMap ℂ (DiagAlg n) c * f)
          rw [← directLimitOf_diag_algebraMap n c,
            ← map_mul (directLimitOf diagBondRingHom n)]
        rw [hmul]
        simp only [directLimitOf_apply]
        change normalizedTrace n (c • f) = c * normalizedTrace n f
        exact (normalizedTraceLinear n).map_smul c f

@[simp] theorem normalizedTraceLimit_injection (n : ℕ) (f : DiagAlg n) :
    normalizedTraceLimit (diagonalUHFInjection n f) = normalizedTrace n f := by
  rfl

theorem normalizedTraceLimit_unique
    (f : DirectLimitSuperClosure diagBondRingHom →ₗ[ℂ] ℂ)
    (hf : ∀ n (g : DiagAlg n),
      f (diagonalUHFInjection n g) = normalizedTrace n g) :
    f = normalizedTraceLimit := by
  ext x
  rcases DirectLimit.exists_eq_mk
      (f := fun m n h => bondMap diagBondRingHom m n h) x with ⟨n, g, hx⟩
  rw [hx]
  exact (hf n g).trans (normalizedTraceLimit_injection n g).symm

end InfoGeometry.Canonical.CPTKMSColimitTower

end noncomputable section
