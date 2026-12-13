/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl11StarUniversal
import InfoGeometry.Clifford.Cl11Matrix
import InfoGeometry.Clifford.Cl11StarAlgebraColimit
import InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
import InfoGeometry.Modular.ModularColimitFlowStructures
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Infinite dimension of the real matrix tensor colimit

Every full matrix stage embeds faithfully and real-linearly into the existing
limit. Its dimension is `4^n`; these dimensions have no finite upper bound.
The conclusion concerns the actual algebraic quotient, without a completion.

## BUCKET 1: Proved
Finite-stage dimension, faithful stage inclusion, infinite-dimensionality of
the algebraic limit, and non-surjectivity of every individual stage map.

## BUCKET 2: Conditional
No conditional theorem is declared in this module.

## BUCKET 3: Open boundary
No norm completion, operator topology, or analytic limit is constructed here.
-/

namespace InfoGeometry.Clifford.Cl11ColimitDimension

open Cl11TensorTowerLimit Cl11StarUniversal TowerMatrix
open InfoGeometry.Algebra.DirectLimitSuperClosureLemmas
open InfoGeometry.Clifford.Cl11TensorTower

/-- The full real matrix algebra at stage n has dimension `4^n`. -/
theorem finrank_stage (n : ℕ) : Module.finrank ℝ (Stage n) = 4 ^ n := by
  change Module.finrank ℝ (Matrix (Idx n) (Idx n) ℝ) = 4 ^ n
  rw [Module.finrank_matrix, Module.finrank_self, mul_one, idx_card_pow_two,
    ← mul_pow]
  norm_num

/-- Any finite-dimensional target of a faithful stage inclusion has at least
the dimension of that full matrix stage. -/
theorem stage_dimension_le {B : Type*} [AddCommGroup B] [Module ℝ B]
    [FiniteDimensional ℝ B] (n : ℕ) (f : Stage n →ₗ[ℝ] B)
    (hf : Function.Injective f) : 4 ^ n ≤ Module.finrank ℝ B := by
  rw [← finrank_stage n]
  exact LinearMap.finrank_le_finrank_of_injective hf

/-- The existing real tensor-limit quotient is genuinely infinite-dimensional. -/
theorem not_finiteDimensional : ¬ FiniteDimensional ℝ Limit := by
  intro h
  let _ := h
  let n := Module.finrank ℝ Limit
  have hbound : 4 ^ n ≤ n :=
    stage_dimension_le n (ofStageStarAlgHom n).toLinearMap
      (ofStageStarAlgHom_injective n)
  exact (Nat.lt_pow_self (by decide : 1 < 4)).not_ge hbound

/-- No single finite tensor head exhausts the algebraic operator colimit.

Each `Stage n` is finite-dimensional, while `Limit` is not. Thus the finite
head represents an embedded part of the operator algebra, never its entirety;
this statement is purely algebraic and does not refer to a completion. -/
theorem ofStageStarAlgHom_not_surjective (n : ℕ) :
    ¬ Function.Surjective (ofStageStarAlgHom n).toLinearMap := by
  intro hsurj
  have hfinite : FiniteDimensional ℝ Limit :=
    FiniteDimensional.of_surjective (ofStageStarAlgHom n).toLinearMap hsurj
  exact not_finiteDimensional hfinite

/-- Every element of the infinite Cl(1,1) tensor-limit carrier has a
finite-stage representative, while no single finite stage exhausts the
colimit (`ofStageStarAlgHom_not_surjective`).  Finite representation and
finite carrier are different statements. -/
theorem exists_ofStage (x : Limit) : ∃ n, ∃ X : Stage n, ofStage n X = x := by
  simpa [Limit, ofStage] using
    (InfoGeometry.Algebra.DirectLimitSuperClosureLemmas.exists_directLimitOf stageBond x)

noncomputable section

/-! ## Concrete star-directed system and colimit cocone

The `ModularColimitFlow` abstractions are instantiated here with actual stage
maps and proved cocone laws.  No `StarDirectedSystem` or `ColimitCocone` field
is assumed: every field is discharged by the kernel from the tensor-tower
bonding maps and the direct-limit equality/representative lemmas.
-/

/-- The iterated bonding map respects the real scalar action. -/
theorem bondMap_algebraMap {i j : ℕ} (hij : i ≤ j) (r : ℝ) :
    bondMap stageBond i j hij (algebraMap ℝ (Stage i) r) =
      algebraMap ℝ (Stage j) r := by
  refine Nat.le_induction
    (m := i)
    (motive := fun t ht =>
      bondMap stageBond i t ht (algebraMap ℝ (Stage i) r) =
        algebraMap ℝ (Stage t) r)
    ?base ?succ j hij
  · simp [bondMap_refl]
  · intro t ht ih
    rw [bondMap_succ stageBond i t ht]
    change stageEmbed t (bondMap stageBond i t ht (algebraMap ℝ (Stage i) r)) =
      algebraMap ℝ (Stage (t + 1)) r
    rw [ih]
    exact (stageEmbed t).commutes r

/-- The iterated bonding map as a star-algebra homomorphism. -/
def stageStarAlgHom {i j : ℕ} (hij : i ≤ j) : Stage i →⋆ₐ[ℝ] Stage j where
  toAlgHom :=
    { toRingHom := bondMap stageBond i j hij
      commutes' := by
        intro r
        exact bondMap_algebraMap hij r }
  map_star' := bondMap_star i j hij

/-- Concrete star-directed system of the real Cl(1,1) tensor tower. -/
def cl11StarSystem :
    InfoGeometry.Modular.Colimit.StarDirectedSystem (R := ℝ) ℕ Stage where
  map := fun {i j} hij => stageStarAlgHom hij
  map_self := by
    intro i x
    change bondMap stageBond i i le_rfl x = x
    simp [bondMap_refl]
  map_trans := by
    intro i j k hij hjk x
    change bondMap stageBond i k (hij.trans hjk) x =
      bondMap stageBond j k hjk (bondMap stageBond i j hij x)
    exact bondMap_apply_trans stageBond i j k hij hjk x

/-- Concrete colimit cocone over the star-directed tensor tower.  All four
fields are proved, not supplied: commutation from `directLimitOf_bondMap`,
surjectivity from `exists_ofStage`, and injectivity from the direct-limit
equality criterion. -/
def cl11ColimitCocone :
    InfoGeometry.Modular.Colimit.ColimitCocone (R := ℝ) ℕ Stage cl11StarSystem Limit where
  inr := ofStageStarAlgHom
  inr_comm := by
    intro i j hij x
    change ofStage j (bondMap stageBond i j hij x) = ofStage i x
    exact directLimitOf_bondMap stageBond i j hij x
  surj_dense := by
    intro x
    obtain ⟨n, X, hX⟩ := exists_ofStage x
    exact ⟨n, X, hX⟩
  inr_inj := by
    intro i x y hxy
    change ofStage i x = ofStage i y at hxy
    obtain ⟨k, hik, hik', heq⟩ :=
      (directLimitOf_eq_iff_eventually stageBond x y).mp hxy
    refine ⟨k, hik, ?_⟩
    change bondMap stageBond i k hik x = bondMap stageBond i k hik y
    simpa using heq

/-! ### Genuine nontrivial flow on the matrix stages

`NormedSpace.exp` on matrices needs only the topological ring structure, so the
native matrix (Pi) topology is used throughout.  This avoids any conflict with
the operator-norm instances and makes star and continuity instances agree.
-/

/-- Matrix-native adjoint flow `exp(-tH) X exp(tH)`. -/
def matExpFlow {n : ℕ} (H X : Mat n) (t : ℝ) : Mat n :=
  NormedSpace.exp ((-t) • H) * X * NormedSpace.exp (t • H)

theorem matExpFlow_zero {n : ℕ} (H X : Mat n) : matExpFlow H X 0 = X := by
  simp [matExpFlow]

theorem matExp_exp_mul_exp {n : ℕ} (H : Mat n) (t : ℝ) :
    NormedSpace.exp ((-t) • H) * NormedSpace.exp (t • H) = 1 := by
  have hcomm : Commute ((-t) • H) (t • H) :=
    ((Commute.refl H).smul_left (-t)).smul_right t
  rw [← Matrix.exp_add_of_commute ((-t) • H) (t • H) hcomm, ← add_smul, neg_add_cancel, zero_smul,
    NormedSpace.exp_zero]

theorem matExpFlow_one {n : ℕ} (H : Mat n) (t : ℝ) : matExpFlow H (1 : Mat n) t = 1 := by
  simpa [matExpFlow] using matExp_exp_mul_exp H t

theorem matExpFlow_add {n : ℕ} (H X : Mat n) (s t : ℝ) :
    matExpFlow H X (s + t) = matExpFlow H (matExpFlow H X t) s := by
  let _ : Algebra ℚ ℝ := inferInstance
  have h1 : Commute ((-s) • H) ((-t) • H) :=
    ((Commute.refl H).smul_left (-s)).smul_right (-t)
  have h2 : Commute (t • H) (s • H) :=
    ((Commute.refl H).smul_left t).smul_right s
  unfold matExpFlow
  rw [show -(s + t) = -s + -t by ring, add_smul, Matrix.exp_add_of_commute ((-s) • H) ((-t) • H) h1]
  rw [add_smul, add_comm (s • H) (t • H), Matrix.exp_add_of_commute (t • H) (s • H) h2]
  simp only [mul_assoc]

theorem matExpFlow_mul {n : ℕ} (H X Y : Mat n) (t : ℝ) :
    matExpFlow H (X * Y) t = matExpFlow H X t * matExpFlow H Y t := by
  unfold matExpFlow
  let _ : Algebra ℚ ℝ := inferInstance
  have hcomm : Commute (t • H) ((-t) • H) :=
    ((Commute.refl H).smul_left t).smul_right (-t)
  have hinv : NormedSpace.exp (t • H) * NormedSpace.exp ((-t) • H) = 1 := by
    rw [← Matrix.exp_add_of_commute (t • H) ((-t) • H) hcomm, ← add_smul, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc
    NormedSpace.exp ((-t) • H) * (X * Y) * NormedSpace.exp (t • H)
        = NormedSpace.exp ((-t) • H) * X * 1 * Y * NormedSpace.exp (t • H) := by
            simp only [mul_assoc, mul_one]
    _ = NormedSpace.exp ((-t) • H) * X *
          (NormedSpace.exp (t • H) * NormedSpace.exp ((-t) • H)) *
          Y * NormedSpace.exp (t • H) := by rw [hinv]
    _ = (NormedSpace.exp ((-t) • H) * X * NormedSpace.exp (t • H)) *
          (NormedSpace.exp ((-t) • H) * Y * NormedSpace.exp (t • H)) := by
            simp only [mul_assoc]

theorem matExpFlow_commutes {n : ℕ} (H : Mat n) (t : ℝ) (r : ℝ) :
    matExpFlow H (algebraMap ℝ (Mat n) r) t = algebraMap ℝ (Mat n) r := by
  unfold matExpFlow
  have hHr : Commute (algebraMap ℝ (Mat n) r) H := Algebra.commutes r H
  have hnegc : Commute (NormedSpace.exp ((-t) • H)) (algebraMap ℝ (Mat n) r) :=
    (hHr.smul_right (-t)).symm.exp_left
  have hposc : Commute (NormedSpace.exp (t • H)) (algebraMap ℝ (Mat n) r) :=
    (hHr.smul_right t).symm.exp_left
  calc
    NormedSpace.exp ((-t) • H) * algebraMap ℝ (Mat n) r * NormedSpace.exp (t • H)
        = algebraMap ℝ (Mat n) r *
            (NormedSpace.exp ((-t) • H) * NormedSpace.exp (t • H)) := by
          rw [hnegc.eq, mul_assoc]
    _ = algebraMap ℝ (Mat n) r := by
          rw [matExp_exp_mul_exp, mul_one]

theorem matExpFlow_star_of_skew {n : ℕ} (H : Mat n) (hH : star H = -H)
    (t : ℝ) (X : Mat n) :
    star (matExpFlow H X t) = matExpFlow H (star X) t := by
  unfold matExpFlow
  rw [star_mul, star_mul, NormedSpace.star_exp, NormedSpace.star_exp]
  have hneg : star ((-t) • H) = t • H := by
    rw [star_smul, hH]
    simp
  have hpos : star (t • H) = (-t) • H := by
    rw [star_smul, hH]
    simp
  rw [hneg, hpos]
  simp [mul_assoc]

/-- Shifted stage tower: stage `n` is the original stage `n + 1`. -/
abbrev StageS (n : ℕ) : Type := Stage (n + 1)

instance stageNormedRingNative (n : ℕ) : NormedRing (Stage n) := Matrix.linftyOpNormedRing
instance stageNormedAlgebraNative (n : ℕ) : NormedAlgebra ℝ (Stage n) := Matrix.linftyOpNormedAlgebra
instance stageNormedAlgebraRat (n : ℕ) : NormedAlgebra ℚ (Stage n) :=
  NormedAlgebra.restrictScalars ℚ ℝ (Stage n)

/-- Nonzero skew Hamiltonian on the shifted tower. -/
noncomputable def flowHamiltonian : (n : ℕ) → StageS n
  | 0 => (InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo 1).symm
      (InfoGeometry.Clifford.Cl11Matrix.Eminus)
  | n + 1 => stageEmbed (n + 1) (flowHamiltonian n)

theorem flowHamiltonian_skew (n : ℕ) :
    star (flowHamiltonian n) = -(flowHamiltonian n) := by
  induction n with
  | zero =>
      unfold flowHamiltonian
      apply (InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo 1).injective
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo,
          Matrix.reindexAlgEquiv, Matrix.reindex,
          InfoGeometry.Clifford.Cl11Matrix.Eminus]
  | succ n ih =>
      change star (stageEmbed (n + 1) (flowHamiltonian n)) =
        -stageEmbed (n + 1) (flowHamiltonian n)
      rw [← stageEmbed_star (n + 1), ih, map_neg]

/-- The genuine star-automorphism at a shifted stage. -/
noncomputable def flowHom (n : ℕ) (t : ℝ) : StageS n →⋆ₐ[ℝ] StageS n where
  toFun := fun X => matExpFlow (flowHamiltonian n) X t
  map_zero' := by simp [matExpFlow]
  map_one' := matExpFlow_one (flowHamiltonian n) t
  map_add' := by
    intro X Y
    simp [matExpFlow, mul_add, add_mul]
  map_mul' := fun X Y => matExpFlow_mul (flowHamiltonian n) X Y t
  commutes' := matExpFlow_commutes (flowHamiltonian n) t
  map_star' := fun X => (matExpFlow_star_of_skew (flowHamiltonian n)
    (flowHamiltonian_skew n) t X).symm

/-- Continuous algebra hom for a stage embedding (Pi topology throughout). -/
noncomputable def stageContinuousAlgHom (n : ℕ) : StageS n →A[ℝ] StageS (n + 1) :=
  ContinuousAlgHom.mk (stageEmbed (n + 1))
    (LinearMap.continuous_of_finiteDimensional (stageEmbed (n + 1)).toLinearMap)

/-- One-step intertwining of the genuine flow. -/
theorem flowHom_intertwine (n : ℕ) (t : ℝ) (X : StageS n) :
    stageEmbed (n + 1) (flowHom n t X) = flowHom (n + 1) t (stageEmbed (n + 1) X) := by
  let _ : Algebra ℚ (StageS n) := inferInstance
  let _ : Algebra ℚ (StageS (n + 1)) := inferInstance
  change stageEmbed (n + 1) (matExpFlow (flowHamiltonian n) X t) =
    matExpFlow (flowHamiltonian (n + 1)) (stageEmbed (n + 1) X) t
  unfold matExpFlow
  rw [map_mul, map_mul]
  let f : StageS n →+* StageS (n + 1) := (stageContinuousAlgHom n).toAlgHom.toRingHom
  have hf : Continuous f := (stageContinuousAlgHom n).cont
  have heq : ∀ x : StageS n, stageEmbed (n + 1) x = f x := by
    intro x
    rfl
  simp_rw [heq]
  have hneg : f (NormedSpace.exp ((-t) • flowHamiltonian n)) =
      NormedSpace.exp (f ((-t) • flowHamiltonian n)) :=
    NormedSpace.map_exp f hf ((-t) • flowHamiltonian n)
  have hpos : f (NormedSpace.exp (t • flowHamiltonian n)) =
      NormedSpace.exp (f (t • flowHamiltonian n)) :=
    NormedSpace.map_exp f hf (t • flowHamiltonian n)
  rw [hneg, hpos]
  have hsmulneg : f ((-t) • flowHamiltonian n) = (-t) • flowHamiltonian (n + 1) := by
    dsimp [f]
    change (stageContinuousAlgHom n).toAlgHom ((-t) • flowHamiltonian n) =
      (-t) • (stageContinuousAlgHom n).toAlgHom (flowHamiltonian n)
    rw [map_smul]
  have hsmulpos : f (t • flowHamiltonian n) = t • flowHamiltonian (n + 1) := by
    dsimp [f]
    change (stageContinuousAlgHom n).toAlgHom (t • flowHamiltonian n) =
      t • (stageContinuousAlgHom n).toAlgHom (flowHamiltonian n)
    rw [map_smul]
  rw [hsmulneg, hsmulpos]

/-- Shifted star-directed system from tensor bonds. -/
noncomputable def cl11StarSystemS :
    InfoGeometry.Modular.Colimit.StarDirectedSystem (R := ℝ) ℕ StageS where
  map := fun {i j} hij => stageStarAlgHom (Nat.add_le_add_right hij 1)
  map_self := by
    intro i X
    change bondMap stageBond (i + 1) (i + 1) le_rfl X = X
    simp [bondMap_refl]
  map_trans := by
    intro i j k hij hjk X
    change bondMap stageBond (i + 1) (k + 1)
        (Nat.add_le_add_right (hij.trans hjk) 1) X =
      bondMap stageBond (j + 1) (k + 1) (Nat.add_le_add_right hjk 1)
        (bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right hij 1) X)
    exact bondMap_apply_trans stageBond (i + 1) (j + 1) (k + 1)
      (Nat.add_le_add_right hij 1) (Nat.add_le_add_right hjk 1) X

/-- The genuine flow respects iterated bonding maps. -/
theorem flowHom_bondMap (i j : ℕ) (hij : i ≤ j) (t : ℝ) (X : StageS i) :
    flowHom j t
        (bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right hij 1) X) =
      bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right hij 1)
        (flowHom i t X) := by
  refine Nat.le_induction ?base ?succ j hij
  · simp [bondMap_refl]
  · intro k hk ih
    rw [bondMap_succ stageBond (i + 1) (k + 1) (Nat.add_le_add_right hk 1)]
    change flowHom (k + 1) t
        (stageEmbed (k + 1)
          (bondMap stageBond (i + 1) (k + 1) (Nat.add_le_add_right hk 1) X)) =
      stageEmbed (k + 1)
        (bondMap stageBond (i + 1) (k + 1) (Nat.add_le_add_right hk 1)
          (flowHom i t X))
    rw [← flowHom_intertwine k t, ih]

/-- Concrete nontrivial local flow: every field is proved, none assumed. -/
noncomputable def cl11NontrivialLocalFlow :
    InfoGeometry.Modular.Colimit.LocalModularFlow (R := ℝ) ℕ StageS cl11StarSystemS where
  flow := flowHom
  flow_zero := by
    intro i X
    exact matExpFlow_zero (flowHamiltonian i) X
  flow_add := by
    intro i s t X
    exact matExpFlow_add (flowHamiltonian i) X s t
  intertwine := by
    intro i j hij t X
    simpa [cl11StarSystemS, stageStarAlgHom] using (flowHom_bondMap i j hij t X).symm

/-- Concrete colimit cocone over the shifted tower; every field is proved. -/
noncomputable def cl11ColimitCoconeS :
    InfoGeometry.Modular.Colimit.ColimitCocone (R := ℝ) ℕ StageS cl11StarSystemS Limit where
  inr := fun i => ofStageStarAlgHom (i + 1)
  inr_comm := by
    intro i j hij X
    change ofStageStarAlgHom (j + 1)
        (bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right hij 1) X) =
      ofStageStarAlgHom (i + 1) X
    exact directLimitOf_bondMap stageBond (i + 1) (j + 1)
      (Nat.add_le_add_right hij 1) X
  surj_dense := by
    intro x
    obtain ⟨n, X, hX⟩ := exists_ofStage x
    refine ⟨n, bondMap stageBond n (n + 1) (Nat.le_succ n) X, ?_⟩
    calc
      ofStage (n + 1) (bondMap stageBond n (n + 1) (Nat.le_succ n) X) = ofStage n X := by
        simpa [ofStage] using
          (directLimitOf_bondMap stageBond n (n + 1) (Nat.le_succ n) X)
      _ = x := hX
  inr_inj := by
    intro i X Y hXY
    change ofStage (i + 1) X = ofStage (i + 1) Y at hXY
    obtain ⟨k, hik, hik', heq⟩ :=
      (directLimitOf_eq_iff_eventually stageBond X Y).mp hXY
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    subst k
    refine ⟨j, Nat.succ_le_succ_iff.mp hik, ?_⟩
    change bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right
      (Nat.succ_le_succ_iff.mp hik) 1) X =
      bondMap stageBond (i + 1) (j + 1) (Nat.add_le_add_right
        (Nat.succ_le_succ_iff.mp hik) 1) Y
    simpa using heq

theorem flowHom_zero (i : ℕ) (X : StageS i) : flowHom i 0 X = X := by
  simpa [flowHom] using matExpFlow_zero (flowHamiltonian i) X

theorem flowHom_add (i : ℕ) (s t : ℝ) (X : StageS i) :
    flowHom i (s + t) X = flowHom i s (flowHom i t X) := by
  simpa [flowHom] using matExpFlow_add (flowHamiltonian i) X s t

theorem flowHom_star (i : ℕ) (t : ℝ) (X : StageS i) :
    flowHom i t (star X) = star (flowHom i t X) := by
  simpa [flowHom] using (matExpFlow_star_of_skew (flowHamiltonian i)
    (flowHamiltonian_skew i) t X).symm

/-- The nontrivial flow on the concrete infinite carrier, evaluated through
the proved cocone representative; no generic field-reading lemma is used. -/
noncomputable def cl11FlowVal (t : ℝ) (x : Limit) : Limit :=
  let rep := cl11ColimitCoconeS.surj_dense x
  cl11ColimitCoconeS.inr rep.choose
    (flowHom rep.choose t rep.choose_spec.choose)

theorem cl11FlowVal_inr (t : ℝ) (i : ℕ) (X : StageS i) :
    cl11FlowVal t (cl11ColimitCoconeS.inr i X) =
      cl11ColimitCoconeS.inr i (flowHom i t X) := by
  dsimp [cl11FlowVal]
  set rep := cl11ColimitCoconeS.surj_dense (cl11ColimitCoconeS.inr i X)
  have h_eq : cl11ColimitCoconeS.inr rep.choose rep.choose_spec.choose =
      cl11ColimitCoconeS.inr i X := rep.choose_spec.choose_spec
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge rep.choose i
  have h_eq_k : cl11ColimitCoconeS.inr k
      (cl11StarSystemS.map hik rep.choose_spec.choose) =
      cl11ColimitCoconeS.inr k (cl11StarSystemS.map hjk X) := by
    rw [cl11ColimitCoconeS.inr_comm hik, cl11ColimitCoconeS.inr_comm hjk, h_eq]
  obtain ⟨m, hkm, h_eq_m⟩ := cl11ColimitCoconeS.inr_inj _ _ h_eq_k
  have h_eq_map : cl11StarSystemS.map (le_trans hik hkm) rep.choose_spec.choose =
      cl11StarSystemS.map (le_trans hjk hkm) X := by
    rw [cl11StarSystemS.map_trans hik hkm, cl11StarSystemS.map_trans hjk hkm, h_eq_m]
  calc
    cl11ColimitCoconeS.inr rep.choose
        (flowHom rep.choose t rep.choose_spec.choose)
      = cl11ColimitCoconeS.inr m
          (cl11StarSystemS.map (le_trans hik hkm)
            (flowHom rep.choose t rep.choose_spec.choose)) := by
        rw [cl11ColimitCoconeS.inr_comm (le_trans hik hkm)]
    _ = cl11ColimitCoconeS.inr m
          (flowHom m t
            (cl11StarSystemS.map (le_trans hik hkm) rep.choose_spec.choose)) := by
        rw [show cl11StarSystemS.map (le_trans hik hkm)
              (flowHom rep.choose t rep.choose_spec.choose) =
            flowHom m t (cl11StarSystemS.map (le_trans hik hkm) rep.choose_spec.choose) from by
              simpa [cl11StarSystemS, stageStarAlgHom] using
                (flowHom_bondMap rep.choose m (le_trans hik hkm) t rep.choose_spec.choose).symm]
    _ = cl11ColimitCoconeS.inr m
          (flowHom m t
            (cl11StarSystemS.map (le_trans hjk hkm) X)) := by
        rw [h_eq_map]
    _ = cl11ColimitCoconeS.inr m
          (cl11StarSystemS.map (le_trans hjk hkm)
            (flowHom i t X)) := by
        rw [show cl11StarSystemS.map (le_trans hjk hkm) (flowHom i t X) =
            flowHom m t (cl11StarSystemS.map (le_trans hjk hkm) X) from by
              simpa [cl11StarSystemS, stageStarAlgHom] using
                (flowHom_bondMap i m (le_trans hjk hkm) t X).symm]
    _ = cl11ColimitCoconeS.inr i (flowHom i t X) := by
        rw [cl11ColimitCoconeS.inr_comm (le_trans hjk hkm)]

theorem cl11FlowVal_zero (x : Limit) : cl11FlowVal 0 x = x := by
  obtain ⟨i, X, rfl⟩ := cl11ColimitCoconeS.surj_dense x
  rw [cl11FlowVal_inr 0 i X, flowHom_zero i X]

theorem cl11FlowVal_add (s t : ℝ) (x : Limit) :
    cl11FlowVal (s + t) x = cl11FlowVal s (cl11FlowVal t x) := by
  obtain ⟨i, X, rfl⟩ := cl11ColimitCoconeS.surj_dense x
  rw [cl11FlowVal_inr (s + t) i X, flowHom_add i s t X,
      cl11FlowVal_inr t i X, cl11FlowVal_inr s i
        (flowHom i t X)]

theorem cl11FlowVal_star (t : ℝ) (x : Limit) :
    cl11FlowVal t (star x) = star (cl11FlowVal t x) := by
  obtain ⟨i, X, rfl⟩ := cl11ColimitCoconeS.surj_dense x
  rw [← map_star (cl11ColimitCoconeS.inr i),
      cl11FlowVal_inr t i (star X),
      map_star (flowHom i t),
      cl11FlowVal_inr t i X,
      map_star (cl11ColimitCoconeS.inr i)]

noncomputable def cl11NontrivialLimitFlow (t : ℝ) (x : Limit) : Limit := cl11FlowVal t x

theorem cl11NontrivialLimitFlow_inr (t : ℝ) (i : ℕ) (X : StageS i) :
    cl11NontrivialLimitFlow t (ofStageStarAlgHom (i + 1) X) =
      ofStageStarAlgHom (i + 1) (flowHom i t X) := by
  unfold cl11NontrivialLimitFlow cl11FlowVal
  exact cl11FlowVal_inr t i X

theorem cl11NontrivialLimitFlow_zero (x : Limit) : cl11NontrivialLimitFlow 0 x = x :=
  cl11FlowVal_zero x

theorem cl11NontrivialLimitFlow_add (s t : ℝ) (x : Limit) :
    cl11NontrivialLimitFlow (s + t) x =
      cl11NontrivialLimitFlow s (cl11NontrivialLimitFlow t x) :=
  cl11FlowVal_add s t x

theorem cl11NontrivialLimitFlow_star (t : ℝ) (x : Limit) :
    cl11NontrivialLimitFlow t (star x) = star (cl11NontrivialLimitFlow t x) :=
  cl11FlowVal_star t x

end

end InfoGeometry.Clifford.Cl11ColimitDimension
