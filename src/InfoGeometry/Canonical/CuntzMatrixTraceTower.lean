/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

/- SPDX-License-Identifier: Apache-2.0 -/

import InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Algebra.Star.StarAlgHom
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic

/-!
# Raw matrix trace tower interface

The matrix stages have a canonical normalized trace and positivity lemmas, but
the repository does not yet contain a proved successor embedding between the
different matrix sizes.  This owner records that missing input explicitly and
derives the filtered maps and trace compatibility from it.  It does not invent
an order on matrix algebras in order to coerce the raw functional into the
`State` type.
-/

noncomputable section

namespace InfoGeometry.Canonical.CuntzMatrixTraceTower

open InfoGeometry.Canonical.CuntzMatrixTowerInstantiation
open CategoryTheory CategoryTheory.Limits

open scoped Kronecker

/-! ### Concrete noncommutative successor map

The standard index `Fin (2^n)` is related to the tensor index of the
Kronecker product by an explicit finite equivalence.  The successor map below
is therefore the matrix-algebra embedding `A ↦ A ⊗ I₂`, transported through
that equivalence.  No order structure on the full matrix carrier is used.
-/

noncomputable def stageIndexEquiv (n : ℕ) :
    (Fin (2 ^ n) × Fin 2) ≃ Fin (2 ^ (n + 1)) :=
  finProdFinEquiv.trans (finCongr (by simp [pow_succ, Nat.mul_comm]))

noncomputable def concreteStep (n : ℕ) :
    MatrixStage n →⋆ₐ[ℂ] MatrixStage (n + 1) where
  toFun A := (Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n))
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  map_one' := by
    simp
  map_mul' A B := by
    have hkr : (A * B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          (B ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simpa using (Matrix.mul_kronecker_mul A B
        (1 : Matrix (Fin 2) (Fin 2) ℂ) (1 : Matrix (Fin 2) (Fin 2) ℂ))
    rw [hkr]
    exact (Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n)).map_mul _ _
  map_zero' := by
    simp
  map_add' A B := by
    change (Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n))
      ((A + B) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [Matrix.add_kronecker]
    exact (Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n)).map_add _ _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp [Matrix.smul_kronecker]
  map_star' A := by
    ext i j
    simp only [Matrix.reindexAlgEquiv, Matrix.star_apply]
    cases hi : (stageIndexEquiv n).symm i with
    | mk i₁ i₂ =>
      cases hj : (stageIndexEquiv n).symm j with
      | mk j₁ j₂ =>
        fin_cases i₂ <;> fin_cases j₂ <;>
          simp [hi, hj, Matrix.star_apply]

lemma trace_reindex {m n R : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [CommSemiring R]
    (e : m ≃ n) (A : Matrix m m R) :
    Matrix.trace ((Matrix.reindexAlgEquiv R R e) A) = Matrix.trace A := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.reindexAlgEquiv]
  change (∑ x : n, A (e.symm x) (e.symm x)) = ∑ i : m, A i i
  exact Equiv.sum_comp e.symm (fun i : m => A i i)

lemma concreteStep_trace (n : ℕ) (A : MatrixStage n) :
    Matrix.trace (concreteStep n A) = 2 * Matrix.trace A := by
  change Matrix.trace ((Matrix.reindexAlgEquiv ℂ ℂ (stageIndexEquiv n))
    (A ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) = _
  rw [trace_reindex, Matrix.trace_kronecker]
  simp
  ring

theorem concreteStep_injective (n : ℕ) :
    Function.Injective (concreteStep n) := by
  intro A B hAB
  ext i j
  let e := stageIndexEquiv n
  have hentry := congrArg
    (fun M : MatrixStage (n + 1) => M (e (i, 0)) (e (j, 0))) hAB
  simpa [concreteStep, e, Matrix.reindexAlgEquiv] using hentry

/-- Successor maps and preservation of the normalized matrix trace. -/
structure Data where
  step : ∀ n, MatrixStage n →⋆ₐ[ℂ] MatrixStage (n + 1)
  trace_compatible : ∀ n A,
    matrixTraceState (n + 1) (step n A) = matrixTraceState n A

/-! The abstract interface now has a concrete noncommutative matrix instance.
The only scalar calculation here is normalization of the genuine matrix
trace; positivity and the algebra map are supplied by the matrix owners
above, not by an artificial order on matrices. -/

def concreteData : Data where
  step := concreteStep
  trace_compatible := by
    intro n A
    dsimp [matrixTraceState, matrixTraceFunctional]
    rw [Matrix.traceLinearMap_apply, Matrix.traceLinearMap_apply]
    rw [concreteStep_trace]
    rw [pow_succ]
    field_simp [show (2 : ℂ) ^ n ≠ 0 by norm_num]

/-- Iterate the supplied successor embedding along a proof `i ≤ j`. -/
def map (T : Data) {i j : ℕ} (hij : i ≤ j) :
    MatrixStage i →⋆ₐ[ℂ] MatrixStage j :=
  Nat.leRecOn hij
    (fun {k} (f : MatrixStage i →⋆ₐ[ℂ] MatrixStage k) =>
      (T.step k).comp f)
    (StarAlgHom.id ℂ (MatrixStage i))

@[simp] theorem map_id (T : Data) (i : ℕ) :
    map T (le_refl i) = StarAlgHom.id ℂ (MatrixStage i) := by
  dsimp [map]
  exact Nat.leRecOn_self (motive := fun k => MatrixStage i →⋆ₐ[ℂ] MatrixStage k)
    (StarAlgHom.id ℂ (MatrixStage i))

theorem map_succ (T : Data) {i j : ℕ} (hij : i ≤ j) :
    map T (Nat.le.step hij) = (T.step j).comp (map T hij) := by
  dsimp [map]
  exact Nat.leRecOn_succ (motive := fun k => MatrixStage i →⋆ₐ[ℂ] MatrixStage k)
    hij (StarAlgHom.id ℂ (MatrixStage i))

theorem map_comp (T : Data) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (map T hjk).comp (map T hij) = map T (le_trans hij hjk) := by
  induction hjk with
  | refl =>
      rw [map_id T]
      simp
  | step hjm ih =>
      rw [map_succ T hjm, map_succ T (le_trans hij hjm),
        StarAlgHom.comp_assoc, ih]

theorem trace_compatible (T : Data) {i j : ℕ} (hij : i ≤ j) (A : MatrixStage i) :
    matrixTraceState j (map T hij A) = matrixTraceState i A := by
  induction hij with
  | refl =>
      simp
  | step hjm ih =>
      rw [map_succ T hjm]
      change matrixTraceState _ (T.step _ (map T hjm A)) = _
      rw [T.trace_compatible, ih]

/-! The concrete tower is exposed directly as a filtered family of
`StarAlgHom`s.  These are the actual categorical coherence laws used by a
later colimit owner; no state or order structure is smuggled in here. -/

def concreteMap {i j : ℕ} (hij : i ≤ j) :
    MatrixStage i →⋆ₐ[ℂ] MatrixStage j :=
  map concreteData hij

@[simp] theorem concreteMap_id (i : ℕ) :
    concreteMap (le_refl i) = StarAlgHom.id ℂ (MatrixStage i) := by
  exact map_id concreteData i

theorem concreteMap_comp {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (concreteMap hjk).comp (concreteMap hij) = concreteMap (le_trans hij hjk) := by
  exact map_comp concreteData hij hjk

theorem concreteMap_trace {i j : ℕ} (hij : i ≤ j) (A : MatrixStage i) :
    matrixTraceState j (concreteMap hij A) = matrixTraceState i A := by
  exact trace_compatible concreteData hij A

/-! ### Categorical filtered colimit of the raw matrix tower

The colimit below is a genuine `ModuleCat ℂ` colimit of the supplied
noncommutative matrix embeddings.  No order structure on matrices is used;
the trace functional remains a separate compatible family of scalar maps.
-/

def moduleDiagram (T : Data) : ℕ ⥤ ModuleCat ℂ where
  obj n := ModuleCat.of ℂ (MatrixStage n)
  map f := ModuleCat.ofHom
    ((map T (leOfHom f)).toAlgHom.toLinearMap)
  map_id n := by
    apply ModuleCat.hom_ext
    change (map T (le_refl n)).toAlgHom.toLinearMap = LinearMap.id
    rw [map_id T]
    rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    rw [← map_comp T (leOfHom f) (leOfHom g)]
    rfl

abbrev traceColimit (T : Data) : Type :=
  (colimit (moduleDiagram T) : ModuleCat ℂ)

def traceColimitInclusion (T : Data) (n : ℕ) :
    MatrixStage n →ₗ[ℂ] traceColimit T :=
  (colimit.ι (moduleDiagram T) n).hom

def traceCocone (T : Data) : Cocone (moduleDiagram T) where
  pt := ModuleCat.of ℂ ℂ
  ι :=
    { app := fun n => ModuleCat.ofHom (matrixTraceFunctional n)
      naturality := by
        intro m n f
        apply ModuleCat.hom_ext
        ext A
        change matrixTraceFunctional n (map T (leOfHom f) A) =
          matrixTraceFunctional m A
        simpa [matrixTraceState] using
          trace_compatible T (leOfHom f) A }

def traceColimitFunctional (T : Data) : traceColimit T →ₗ[ℂ] ℂ :=
  (colimit.desc (moduleDiagram T) (traceCocone T)).hom

theorem traceColimitFunctional_inclusion (T : Data) (n : ℕ)
    (A : MatrixStage n) :
    traceColimitFunctional T (traceColimitInclusion T n A) =
      matrixTraceFunctional n A := by
  have h := colimit.ι_desc (traceCocone T) n
  exact congrArg (fun f => f A) h

theorem traceColimitInclusion_transition
    (T : Data) {m n : ℕ} (hmn : m ≤ n) (A : MatrixStage m) :
    traceColimitInclusion T n (map T hmn A) =
      traceColimitInclusion T m A := by
  have h := (colimit.cocone (moduleDiagram T)).w (homOfLE hmn)
  exact congrArg (fun f => f A) h

/-- A linear functional on the colimit is uniquely determined by its values on
the canonical matrix-stage inclusions. -/
theorem traceColimitFunctional_unique
    (T : Data) (f : traceColimit T →ₗ[ℂ] ℂ)
    (hf : ∀ n A,
      f (traceColimitInclusion T n A) = matrixTraceFunctional n A) :
    f = traceColimitFunctional T := by
  let f' : ModuleCat.of ℂ (traceColimit T) ⟶ ModuleCat.of ℂ ℂ := ModuleCat.ofHom f
  let g' : ModuleCat.of ℂ (traceColimit T) ⟶ ModuleCat.of ℂ ℂ :=
    ModuleCat.ofHom (traceColimitFunctional T)
  have hfg : f' = g' := by
    apply colimit.hom_ext
    intro n
    apply ModuleCat.hom_ext
    ext A
    change f (traceColimitInclusion T n (A : MatrixStage n)) =
      traceColimitFunctional T (traceColimitInclusion T n (A : MatrixStage n))
    exact (hf n (A : MatrixStage n)).trans
      (traceColimitFunctional_inclusion T n (A : MatrixStage n)).symm
  exact LinearMap.ext fun x => congrArg (fun k => k.hom x) hfg

end InfoGeometry.Canonical.CuntzMatrixTraceTower
