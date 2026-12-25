/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic
import InfoGeometry.Orthogonal.O55SplitG2TrialityBridge
import InfoGeometry.Orthogonal.O55RelativisticSubalgebras
import InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
import InfoGeometry.Lie.CanonicalZornDerivationDimension
import InfoGeometry.Lie.TrialitySpin44Action
import InfoGeometry.Algebra.Zorn.DerivationTriality

/-!
# Triality Fixed-Point Subalgebra and Orthogonal Embeddings in `so(5,5)`
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.G22TrialityAndOrthogonalChain

open scoped BigOperators
open Matrix
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ManivelG2
open InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge hiding CZ VZ
open InfoGeometry.Lie.CanonicalZornDerivation hiding CZ VZ VDer
open InfoGeometry.Lie.CanonicalZornDerivationDimension hiding VZ VDer
open InfoGeometry.Lie.G2SplitChevalley
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Lie.TrialitySpin44Action
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55SplitG2TrialityBridge
open InfoGeometry.Superalgebra.FiveGradedSuperalgebraFamilies
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section NoncommWitnesses

def mat10UnitA : Matrix (Fin 10) (Fin 10) ℝ := j55Unit 1 2
def mat10UnitB : Matrix (Fin 10) (Fin 10) ℝ := j55Unit 2 3

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 10) (Fin 10) ℝ`. -/
theorem mat10_noncomm_witness :
    mat10UnitA * mat10UnitB ≠ mat10UnitB * mat10UnitA := by
  intro h
  have h13 := congrFun (congrFun h 1) 3
  have hL : (mat10UnitA * mat10UnitB) 1 3 = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (2 : Fin 10)]
    · simp [mat10UnitA, mat10UnitB, j55Unit, matUnit_apply, sign55]
    · intro k _ hk2
      simp [mat10UnitA, j55Unit, matUnit_apply, hk2.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hR : (mat10UnitB * mat10UnitA) 1 3 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp [mat10UnitB, j55Unit, matUnit_apply]
  rw [hL, hR] at h13
  exact one_ne_zero h13

/-- Closed Trap T16 non-commutativity witness for `Matrix (Fin 10) (Fin 10) ℤ`. -/
theorem mat10_int_noncomm_witness :
    P_wittZ * J55Z ≠ J55Z * P_wittZ :=
  P_wittZ_mul_J55Z_ne

end NoncommWitnesses

section TrialityS3AndFixedSubalgebra

private def zornConjEquiv : VZ ≃ₗ[ℝ] VZ where
  toFun := ZornVectorMatrix.conj
  invFun := ZornVectorMatrix.conj
  left_inv := ZornVectorMatrix.conj_conj
  right_inv := ZornVectorMatrix.conj_conj
  map_add' := ZornVectorMatrix.conj_add
  map_smul' := ZornVectorMatrix.conj_smul

private lemma zornBilin44_conj_both (x y : VZ) :
    zornBilin44 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj y) = zornBilin44 x y := by
  have h : zornBilin44 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj y) = zornBilin44 y x := by
    dsimp [zornBilin44]
    rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.trace_mul_comm]
  exact h.trans (zornBilin44_symm y x)

private lemma zorn_trace_associator_eq (x y z : VZ) :
    ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z) =
      ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z)) := by
  have ha := ZornVectorMatrix.trace_associator x y z
  dsimp [ZornVectorMatrix.associator, ZornVectorMatrix.sub, ZornVectorMatrix.add,
    ZornVectorMatrix.neg] at ha
  have hsub : ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z) -
      ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.mul y z)) = 0 := by
    rw [← ZornVectorMatrix.trace_sub]
    exact ha
  exact sub_eq_zero.mp hsub

private lemma trialityTrilinear_conj (x y z : VZ) :
    trialityTrilinear (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y) =
      trialityTrilinear x y z := by
  dsimp [trialityTrilinear]
  rw [← ZornVectorMatrix.conj_mul z x, ← ZornVectorMatrix.conj_mul y (ZornVectorMatrix.mul z x),
    ZornVectorMatrix.trace_conj, ← zorn_trace_associator_eq y z x]
  exact (trialityTrilinear_cyclic x y z).symm

private def conjEnd (A : Module.End ℝ VZ) : Module.End ℝ VZ :=
  zornConjEquiv.toLinearMap.comp (A.comp zornConjEquiv.toLinearMap)

private lemma conjEnd_apply (A : Module.End ℝ VZ) (x : VZ) :
    conjEnd A x = ZornVectorMatrix.conj (A (ZornVectorMatrix.conj x)) := rfl

private lemma conjEnd_conjEnd (A : Module.End ℝ VZ) : conjEnd (conjEnd A) = A := by
  apply LinearMap.ext
  intro x
  simp [conjEnd_apply, ZornVectorMatrix.conj_conj]

private lemma conjEnd_mem_so44 {A : Module.End ℝ VZ} (hA : A ∈ so44ZornLie) :
    conjEnd A ∈ so44ZornLie := by
  intro x y
  change zornBilin44 (ZornVectorMatrix.conj (A (ZornVectorMatrix.conj x))) y +
      zornBilin44 x (ZornVectorMatrix.conj (A (ZornVectorMatrix.conj y))) = 0
  have h1 : zornBilin44 (ZornVectorMatrix.conj (A (ZornVectorMatrix.conj x))) y =
      zornBilin44 (A (ZornVectorMatrix.conj x)) (ZornVectorMatrix.conj y) := by
    have hz := zornBilin44_conj_both (A (ZornVectorMatrix.conj x)) (ZornVectorMatrix.conj y)
    rwa [ZornVectorMatrix.conj_conj] at hz
  have h2 : zornBilin44 x (ZornVectorMatrix.conj (A (ZornVectorMatrix.conj y))) =
      zornBilin44 (ZornVectorMatrix.conj x) (A (ZornVectorMatrix.conj y)) := by
    have hz := zornBilin44_conj_both (ZornVectorMatrix.conj x) (A (ZornVectorMatrix.conj y))
    rwa [ZornVectorMatrix.conj_conj] at hz
  rw [h1, h2]
  exact hA (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj y)

/-- Conjugation involution `A ↦ (x ↦ conj (A (conj x)))` on `so44ZornLie`. -/
def conjSO44 : so44ZornLie ≃ₗ⁅ℝ⁆ so44ZornLie where
  toFun A := ⟨conjEnd A.1, conjEnd_mem_so44 A.2⟩
  invFun A := ⟨conjEnd A.1, conjEnd_mem_so44 A.2⟩
  left_inv A := Subtype.ext (conjEnd_conjEnd A.1)
  right_inv A := Subtype.ext (conjEnd_conjEnd A.1)
  map_add' A B := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [conjEnd_apply, ZornVectorMatrix.conj_add]
  map_smul' r A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    simp [conjEnd_apply, ZornVectorMatrix.conj_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change conjEnd ⁅A.1, B.1⁆ x = ⁅conjEnd A.1, conjEnd B.1⁆ x
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
    change ZornVectorMatrix.conj (A.1 (B.1 (ZornVectorMatrix.conj x)) -
        B.1 (A.1 (ZornVectorMatrix.conj x))) = _
    have hsub_conj : ∀ p q : VZ, ZornVectorMatrix.conj (p - q) =
        ZornVectorMatrix.conj p - ZornVectorMatrix.conj q := ZornVectorMatrix.conj_sub
    rw [hsub_conj]
    simp [conjEnd_apply, ZornVectorMatrix.conj_conj]

/-- Order-2 triality involution `σ` on `SO44TrialityTriple`. -/
def trialitySigma : SO44TrialityTriple ≃ₗ⁅ℝ⁆ SO44TrialityTriple where
  toFun T := ⟨(conjSO44 T.1.1, conjSO44 T.1.2.2, conjSO44 T.1.2.1), fun x y z => by
    have ht := T.2 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y)
    have h1 : trialityTrilinear (ZornVectorMatrix.conj (T.1.1.1 (ZornVectorMatrix.conj x))) y z =
        trialityTrilinear (T.1.1.1 (ZornVectorMatrix.conj x))
          (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y) := by
      have hc := trialityTrilinear_conj (T.1.1.1 (ZornVectorMatrix.conj x))
        (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y)
      rwa [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
    have h2 : trialityTrilinear x (ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj y))) z =
        trialityTrilinear (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z)
          (T.1.2.2.1 (ZornVectorMatrix.conj y)) := by
      rw [trialityTrilinear_cyclic]
      have hc := trialityTrilinear_conj (T.1.2.2.1 (ZornVectorMatrix.conj y))
        (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z)
      rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
      exact hc.trans (by rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic])
    have h3 : trialityTrilinear x y (ZornVectorMatrix.conj (T.1.2.1.1 (ZornVectorMatrix.conj z))) =
        trialityTrilinear (ZornVectorMatrix.conj x) (T.1.2.1.1 (ZornVectorMatrix.conj z))
          (ZornVectorMatrix.conj y) := by
      rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic]
      have hc := trialityTrilinear_conj (T.1.2.1.1 (ZornVectorMatrix.conj z))
        (ZornVectorMatrix.conj y) (ZornVectorMatrix.conj x)
      rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
      exact hc.trans (by rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic])
    change trialityTrilinear (ZornVectorMatrix.conj (T.1.1.1 (ZornVectorMatrix.conj x))) y z +
        trialityTrilinear x (ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj y))) z +
        trialityTrilinear x y (ZornVectorMatrix.conj (T.1.2.1.1 (ZornVectorMatrix.conj z))) = 0
    rw [h1, h2, h3, add_right_comm]
    exact ht⟩
  invFun T := ⟨(conjSO44 T.1.1, conjSO44 T.1.2.2, conjSO44 T.1.2.1), fun x y z => by
    have ht := T.2 (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y)
    have h1 : trialityTrilinear (ZornVectorMatrix.conj (T.1.1.1 (ZornVectorMatrix.conj x))) y z =
        trialityTrilinear (T.1.1.1 (ZornVectorMatrix.conj x))
          (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y) := by
      have hc := trialityTrilinear_conj (T.1.1.1 (ZornVectorMatrix.conj x))
        (ZornVectorMatrix.conj z) (ZornVectorMatrix.conj y)
      rwa [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
    have h2 : trialityTrilinear x (ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj y))) z =
        trialityTrilinear (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z)
          (T.1.2.2.1 (ZornVectorMatrix.conj y)) := by
      rw [trialityTrilinear_cyclic]
      have hc := trialityTrilinear_conj (T.1.2.2.1 (ZornVectorMatrix.conj y))
        (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj z)
      rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
      exact hc.trans (by rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic])
    have h3 : trialityTrilinear x y (ZornVectorMatrix.conj (T.1.2.1.1 (ZornVectorMatrix.conj z))) =
        trialityTrilinear (ZornVectorMatrix.conj x) (T.1.2.1.1 (ZornVectorMatrix.conj z))
          (ZornVectorMatrix.conj y) := by
      rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic]
      have hc := trialityTrilinear_conj (T.1.2.1.1 (ZornVectorMatrix.conj z))
        (ZornVectorMatrix.conj y) (ZornVectorMatrix.conj x)
      rw [ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj] at hc
      exact hc.trans (by rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic])
    change trialityTrilinear (ZornVectorMatrix.conj (T.1.1.1 (ZornVectorMatrix.conj x))) y z +
        trialityTrilinear x (ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj y))) z +
        trialityTrilinear x y (ZornVectorMatrix.conj (T.1.2.1.1 (ZornVectorMatrix.conj z))) = 0
    rw [h1, h2, h3, add_right_comm]
    exact ht⟩
  left_inv T := by
    apply Subtype.ext
    apply Prod.ext
    · exact conjSO44.left_inv T.1.1
    · apply Prod.ext
      · exact conjSO44.left_inv T.1.2.1
      · exact conjSO44.left_inv T.1.2.2
  right_inv T := by
    apply Subtype.ext
    apply Prod.ext
    · exact conjSO44.right_inv T.1.1
    · apply Prod.ext
      · exact conjSO44.right_inv T.1.2.1
      · exact conjSO44.right_inv T.1.2.2
  map_add' T U := by
    apply Subtype.ext
    apply Prod.ext
    · exact _root_.map_add conjSO44 T.1.1 U.1.1
    · apply Prod.ext
      · exact _root_.map_add conjSO44 T.1.2.2 U.1.2.2
      · exact _root_.map_add conjSO44 T.1.2.1 U.1.2.1
  map_smul' r T := by
    apply Subtype.ext
    apply Prod.ext
    · exact _root_.map_smul conjSO44 r T.1.1
    · apply Prod.ext
      · exact _root_.map_smul conjSO44 r T.1.2.2
      · exact _root_.map_smul conjSO44 r T.1.2.1
  map_lie' {T U} := by
    apply Subtype.ext
    apply Prod.ext
    · exact LieEquiv.map_lie conjSO44 T.1.1 U.1.1
    · apply Prod.ext
      · exact LieEquiv.map_lie conjSO44 T.1.2.2 U.1.2.2
      · exact LieEquiv.map_lie conjSO44 T.1.2.1 U.1.2.1

theorem triality_sigma_sq (T : SO44TrialityTriple) :
    trialitySigma (trialitySigma T) = T :=
  trialitySigma.left_inv T

theorem triality_sigma_tau_sigma (T : SO44TrialityTriple) :
    trialitySigma (trialityTau (trialitySigma T)) = trialityTau (trialityTau T) := by
  apply Subtype.ext
  apply Prod.ext
  · exact conjSO44.left_inv T.1.2.2
  · apply Prod.ext
    · exact conjSO44.left_inv T.1.1
    · exact conjSO44.left_inv T.1.2.1

/-- Canonical order-3 cycle `(0 1 2)` in `S₃ = Equiv.Perm (Fin 3)`. -/
def tauPerm : Equiv.Perm (Fin 3) :=
  Equiv.swap 0 2 * Equiv.swap 0 1

/-- Canonical order-2 transposition `(1 2)` in `S₃ = Equiv.Perm (Fin 3)`. -/
def sigmaPerm : Equiv.Perm (Fin 3) :=
  Equiv.swap 1 2

private lemma perm_fin3_cases (g : Equiv.Perm (Fin 3)) :
    g = 1 ∨ g = tauPerm ∨ g = tauPerm * tauPerm ∨
      g = sigmaPerm ∨ g = tauPerm * sigmaPerm ∨ g = sigmaPerm * tauPerm := by
  have hg : g ∈ ({1, tauPerm, tauPerm * tauPerm, sigmaPerm,
      tauPerm * sigmaPerm, sigmaPerm * tauPerm} : Finset (Equiv.Perm (Fin 3))) := by
    revert g
    decide
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hg

/-- Full `S₃ = ⟨τ, σ⟩` Lie automorphism action on `SO44TrialityTriple`. -/
def trialityS3Action (g : Equiv.Perm (Fin 3)) :
    SO44TrialityTriple ≃ₗ⁅ℝ⁆ SO44TrialityTriple :=
  if g 0 = 0 then
    if g 1 = 1 then LieEquiv.refl else trialitySigma
  else if g 0 = 1 then
    if g 1 = 2 then trialityTau else trialitySigma.trans trialityTau
  else
    if g 1 = 0 then trialityTau.trans trialityTau else trialityTau.trans trialitySigma

theorem triality_s3_action_one (T : SO44TrialityTriple) :
    trialityS3Action 1 T = T := by
  simp [trialityS3Action]

theorem triality_s3_action_tau (T : SO44TrialityTriple) :
    trialityS3Action tauPerm T = trialityTau T := by
  have h0 : tauPerm 0 = 1 := by decide
  have h1 : tauPerm 1 = 2 := by decide
  simp [trialityS3Action, h0, h1]

theorem triality_s3_action_sigma (T : SO44TrialityTriple) :
    trialityS3Action sigmaPerm T = trialitySigma T := by
  have h0 : sigmaPerm 0 = 0 := by decide
  have h1 : sigmaPerm 1 = 2 := by decide
  simp [trialityS3Action, h0, h1]

private lemma trialityS3Action_tau2 (T : SO44TrialityTriple) :
    trialityS3Action (tauPerm * tauPerm) T = trialityTau (trialityTau T) := by
  have h0 : (tauPerm * tauPerm) 0 = 2 := by decide
  have h1 : (tauPerm * tauPerm) 1 = 0 := by decide
  simp [trialityS3Action, h0, h1]

private lemma trialityS3Action_tau_sigma (T : SO44TrialityTriple) :
    trialityS3Action (tauPerm * sigmaPerm) T = trialityTau (trialitySigma T) := by
  have h0 : (tauPerm * sigmaPerm) 0 = 1 := by decide
  have h1 : (tauPerm * sigmaPerm) 1 = 0 := by decide
  simp [trialityS3Action, h0, h1]

private lemma trialityS3Action_sigma_tau (T : SO44TrialityTriple) :
    trialityS3Action (sigmaPerm * tauPerm) T = trialitySigma (trialityTau T) := by
  have h0 : (sigmaPerm * tauPerm) 0 = 2 := by decide
  have h1 : (sigmaPerm * tauPerm) 1 = 1 := by decide
  simp [trialityS3Action, h0, h1]

private lemma triality_tau_sigma_tau (X : SO44TrialityTriple) :
    trialityTau (trialitySigma (trialityTau X)) = trialitySigma X := by
  apply Subtype.ext
  rfl

private lemma triality_sigma_tau2 (X : SO44TrialityTriple) :
    trialitySigma (trialityTau (trialityTau X)) = trialityTau (trialitySigma X) := by
  apply Subtype.ext
  rfl

private lemma triality_tau_sigma_tau2 (X : SO44TrialityTriple) :
    trialityTau (trialitySigma (trialityTau (trialityTau X))) = trialitySigma (trialityTau X) := by
  apply Subtype.ext
  rfl

private lemma triality_sigma_tau2_sigma (X : SO44TrialityTriple) :
    trialitySigma (trialityTau (trialityTau (trialitySigma X))) = trialityTau X := by
  apply Subtype.ext
  apply Prod.ext
  · exact conjSO44.left_inv X.1.2.1
  · apply Prod.ext
    · exact conjSO44.left_inv X.1.2.2
    · exact conjSO44.left_inv X.1.1

private lemma triality_tau_mul_eval (h : Equiv.Perm (Fin 3)) (T : SO44TrialityTriple) :
    trialityS3Action (tauPerm * h) T = trialityTau (trialityS3Action h T) := by
  rcases perm_fin3_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have hm : tauPerm * (1 : Equiv.Perm (Fin 3)) = tauPerm := by decide
    rw [hm, triality_s3_action_one, triality_s3_action_tau]
  · rw [triality_s3_action_tau, trialityS3Action_tau2]
  · have h3 : tauPerm * (tauPerm * tauPerm) = 1 := by decide
    rw [h3, triality_s3_action_one, trialityS3Action_tau2, trialityTau_cubed]
  · rw [triality_s3_action_sigma, trialityS3Action_tau_sigma]
  · have hm : tauPerm * (tauPerm * sigmaPerm) = sigmaPerm * tauPerm := by decide
    rw [hm, trialityS3Action_tau_sigma, trialityS3Action_sigma_tau,
      ← triality_sigma_tau_sigma (trialitySigma T), triality_sigma_sq]
  · have hm : tauPerm * (sigmaPerm * tauPerm) = sigmaPerm := by decide
    rw [hm, triality_s3_action_sigma, trialityS3Action_sigma_tau, triality_tau_sigma_tau]

private lemma triality_sigma_mul_eval (h : Equiv.Perm (Fin 3)) (T : SO44TrialityTriple) :
    trialityS3Action (sigmaPerm * h) T = trialitySigma (trialityS3Action h T) := by
  rcases perm_fin3_cases h with rfl | rfl | rfl | rfl | rfl | rfl
  · have hm : sigmaPerm * (1 : Equiv.Perm (Fin 3)) = sigmaPerm := by decide
    rw [hm, triality_s3_action_one, triality_s3_action_sigma]
  · rw [triality_s3_action_tau, trialityS3Action_sigma_tau]
  · have hm : sigmaPerm * (tauPerm * tauPerm) = tauPerm * sigmaPerm := by decide
    rw [hm, trialityS3Action_tau2, trialityS3Action_tau_sigma, triality_sigma_tau2]
  · have h2 : sigmaPerm * sigmaPerm = 1 := by decide
    rw [h2, triality_s3_action_one, triality_s3_action_sigma, triality_sigma_sq]
  · have hm : sigmaPerm * (tauPerm * sigmaPerm) = tauPerm * tauPerm := by decide
    rw [hm, trialityS3Action_tau2, trialityS3Action_tau_sigma, triality_sigma_tau_sigma]
  · have hm : sigmaPerm * (sigmaPerm * tauPerm) = tauPerm := by decide
    rw [hm, triality_s3_action_tau, trialityS3Action_sigma_tau, triality_sigma_sq]

theorem triality_s3_action_mul (g h : Equiv.Perm (Fin 3)) (T : SO44TrialityTriple) :
    trialityS3Action (g * h) T = trialityS3Action g (trialityS3Action h T) := by
  rcases perm_fin3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · have hm : (1 : Equiv.Perm (Fin 3)) * h = h := one_mul h
    rw [hm, triality_s3_action_one]
  · rw [triality_tau_mul_eval, triality_s3_action_tau]
  · rw [mul_assoc, triality_tau_mul_eval, triality_tau_mul_eval, trialityS3Action_tau2]
  · rw [triality_sigma_mul_eval, triality_s3_action_sigma]
  · rw [mul_assoc, triality_tau_mul_eval, triality_sigma_mul_eval, trialityS3Action_tau_sigma]
  · rw [mul_assoc, triality_sigma_mul_eval, triality_tau_mul_eval, trialityS3Action_sigma_tau]

instance : MulAction (Equiv.Perm (Fin 3)) SO44TrialityTriple where
  smul g T := trialityS3Action g T
  one_smul := triality_s3_action_one
  mul_smul g h T := triality_s3_action_mul g h T

/-- Fixed-point Lie subalgebra `so(4,4)^{S₃}` inside `SO44TrialityTriple`. -/
def trialityFixedSubalgebra : LieSubalgebra ℝ SO44TrialityTriple where
  carrier := {T | ∀ g : Equiv.Perm (Fin 3), trialityS3Action g T = T}
  zero_mem' g := map_zero (trialityS3Action g)
  add_mem' {T U} hT hU g := by rw [map_add, hT g, hU g]
  smul_mem' r {T} hT g := by rw [map_smul, hT g]
  lie_mem' {T U} hT hU g := by rw [LieEquiv.map_lie, hT g, hU g]

theorem mem_triality_fixed_subalgebra_iff_tau_sigma (T : SO44TrialityTriple) :
    T ∈ trialityFixedSubalgebra ↔ trialityTau T = T ∧ trialitySigma T = T := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [triality_s3_action_tau] using h tauPerm
    · simpa [triality_s3_action_sigma] using h sigmaPerm
  · rintro ⟨htau, hsig⟩ g
    rcases perm_fin3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact triality_s3_action_one T
    · rw [triality_s3_action_tau, htau]
    · rw [trialityS3Action_tau2, htau, htau]
    · rw [triality_s3_action_sigma, hsig]
    · rw [trialityS3Action_tau_sigma, hsig, htau]
    · rw [trialityS3Action_sigma_tau, htau, hsig]

private lemma zorn_one_eq_cz : canonicalVectorEquiv (1 : CZ) = ZornVectorMatrix.one := rfl

private lemma vder_map_one (D : VDer) : D ZornVectorMatrix.one = 0 := by
  have h := D.map_mul ZornVectorMatrix.one ZornVectorMatrix.one
  have h1 : ZornVectorMatrix.mul ZornVectorMatrix.one (D ZornVectorMatrix.one) =
      D ZornVectorMatrix.one := ZornVectorMatrix.one_mul _
  have h2 : ZornVectorMatrix.mul (D ZornVectorMatrix.one) ZornVectorMatrix.one =
      D ZornVectorMatrix.one := ZornVectorMatrix.mul_one _
  have h3 : ZornVectorMatrix.mul (ZornVectorMatrix.one (R := ℝ)) ZornVectorMatrix.one =
      ZornVectorMatrix.one := ZornVectorMatrix.one_mul _
  change D (ZornVectorMatrix.mul ZornVectorMatrix.one ZornVectorMatrix.one) =
    ZornVectorMatrix.add (ZornVectorMatrix.mul (D ZornVectorMatrix.one) ZornVectorMatrix.one)
      (ZornVectorMatrix.mul ZornVectorMatrix.one (D ZornVectorMatrix.one)) at h
  rw [h3, h1, h2] at h
  have hadd : D ZornVectorMatrix.one = D ZornVectorMatrix.one + D ZornVectorMatrix.one := h
  exact left_eq_add.mp hadd

private lemma vder_trace_zero (D : VDer) (x : VZ) :
    ZornVectorMatrix.trace (D x) = 0 := by
  let p := derivationParameters D
  have hp : parameterDerivation p = D := parameterLinearEquiv.right_inv D
  have hx : D x = parameterAction p x := by
    have h := congrArg (fun f : VDer => f x) hp
    exact h.symm
  rw [hx]
  simp [parameterAction, ZornVectorMatrix.trace]

private lemma vder_conj_comm (D : VDer) (x : VZ) :
    D (ZornVectorMatrix.conj x) = ZornVectorMatrix.conj (D x) := by
  have hc : ZornVectorMatrix.conj x = ZornVectorMatrix.trace x • ZornVectorMatrix.one - x := by
    apply ZornVectorMatrix.ext
    · change x.b = (x.a + x.b) * 1 - x.a; ring
    · funext i; change -x.v i = (x.a + x.b) * 0 - x.v i; ring
    · funext i; change -x.w i = (x.a + x.b) * 0 - x.w i; ring
    · change x.a = (x.a + x.b) * 1 - x.b; ring
  have hcd : ZornVectorMatrix.conj (D x) =
      ZornVectorMatrix.trace (D x) • ZornVectorMatrix.one - D x := by
    apply ZornVectorMatrix.ext
    · change (D x).b = ((D x).a + (D x).b) * 1 - (D x).a; ring
    · funext i; change -(D x).v i = ((D x).a + (D x).b) * 0 - (D x).v i; ring
    · funext i; change -(D x).w i = ((D x).a + (D x).b) * 0 - (D x).w i; ring
    · change (D x).a = ((D x).a + (D x).b) * 1 - (D x).b; ring
  have hadd : ∀ a b : VZ, D (a + b) = D a + D b := fun a b => D.map_add a b
  have hsmul : ∀ (r : ℝ) (a : VZ), D (r • a) = r • D a := fun r a => D.map_smul r a
  have hsub : ∀ a b : VZ, D (a - b) = D a - D b := fun a b => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ b, hadd, hsmul, neg_one_smul, ← sub_eq_add_neg]
  rw [hc, hsub, hsmul, vder_map_one, smul_zero, zero_sub,
    hcd, vder_trace_zero, zero_smul, zero_sub]

private lemma vder_mem_so44 (D : VDer) :
    ({ toFun := D, map_add' := D.map_add, map_smul' := D.map_smul } : Module.End ℝ VZ) ∈
      so44ZornLie := by
  intro x y
  dsimp [zornBilin44]
  have hmul : ZornVectorMatrix.mul (D x) (ZornVectorMatrix.conj y) +
      ZornVectorMatrix.mul x (ZornVectorMatrix.conj (D y)) =
      D (ZornVectorMatrix.mul x (ZornVectorMatrix.conj y)) := by
    rw [← vder_conj_comm, D.map_mul]
    rfl
  have hadd : ZornVectorMatrix.trace (ZornVectorMatrix.mul (D x) (ZornVectorMatrix.conj y)) +
      ZornVectorMatrix.trace (ZornVectorMatrix.mul x (ZornVectorMatrix.conj (D y))) =
      ZornVectorMatrix.trace (ZornVectorMatrix.mul (D x) (ZornVectorMatrix.conj y) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.conj (D y))) :=
    (ZornVectorMatrix.trace_add _ _).symm
  rw [hadd, hmul, vder_trace_zero]

private def vderToSO44Zorn (D : VDer) : so44ZornLie :=
  ⟨{ toFun := D, map_add' := D.map_add, map_smul' := D.map_smul }, vder_mem_so44 D⟩

private def vderToTrialityTriple (D : VDer) : SO44TrialityTriple where
  val := (vderToSO44Zorn D, vderToSO44Zorn D, vderToSO44Zorn D)
  property x y z := by
    dsimp [trialityTrilinear, vderToSO44Zorn]
    have hm1 : ZornVectorMatrix.mul (ZornVectorMatrix.mul (D x) y) z +
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x (D y)) z =
        ZornVectorMatrix.mul (D (ZornVectorMatrix.mul x y)) z := by
      rw [D.map_mul]
      exact (ZornVectorMatrix.add_mul (ZornVectorMatrix.mul (D x) y)
        (ZornVectorMatrix.mul x (D y)) z).symm
    have hm2 : ZornVectorMatrix.mul (D (ZornVectorMatrix.mul x y)) z +
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (D z) =
        D (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z) :=
      (D.map_mul (ZornVectorMatrix.mul x y) z).symm
    have htr1 : ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul (D x) y) z) +
        ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x (D y)) z) =
        ZornVectorMatrix.trace (ZornVectorMatrix.mul (D (ZornVectorMatrix.mul x y)) z) := by
      have hta : ∀ a b : VZ, ZornVectorMatrix.trace a + ZornVectorMatrix.trace b =
          ZornVectorMatrix.trace (a + b) := fun a b => (ZornVectorMatrix.trace_add a b).symm
      rw [hta, hm1]
    have htr2 : ZornVectorMatrix.trace (ZornVectorMatrix.mul (D (ZornVectorMatrix.mul x y)) z) +
        ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (D z)) =
        ZornVectorMatrix.trace (D (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) z)) := by
      have hta : ∀ a b : VZ, ZornVectorMatrix.trace a + ZornVectorMatrix.trace b =
          ZornVectorMatrix.trace (a + b) := fun a b => (ZornVectorMatrix.trace_add a b).symm
      rw [hta, hm2]
    rw [htr1, htr2, vder_trace_zero]

private lemma vderToTrialityTriple_mem_fixed (D : VDer) :
    vderToTrialityTriple D ∈ trialityFixedSubalgebra := by
  rw [mem_triality_fixed_subalgebra_iff_tau_sigma]
  refine ⟨rfl, ?_⟩
  apply Subtype.ext
  have hc : conjSO44 (vderToSO44Zorn D) = vderToSO44Zorn D := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    change ZornVectorMatrix.conj (D (ZornVectorMatrix.conj x)) = D x
    rw [vder_conj_comm, ZornVectorMatrix.conj_conj]
  apply Prod.ext
  · exact hc
  · apply Prod.ext <;> exact hc

private lemma tau_fixed_eq_components {T : SO44TrialityTriple} (hT : trialityTau T = T) :
    T.1.2.1 = T.1.1 ∧ T.1.2.2 = T.1.1 := by
  have h1 := congrArg (fun X : SO44TrialityTriple => X.1.1) hT
  have h2 := congrArg (fun X : SO44TrialityTriple => X.1.2.1) hT
  exact ⟨h1, h2.trans h1⟩

private lemma triality_leibniz_apply (T : SO44TrialityTriple) (x y : VZ) :
    ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y))) =
      ZornVectorMatrix.mul (T.1.1.1 x) y + ZornVectorMatrix.mul x (T.1.2.1.1 y) :=
  so44TrialityToInfinitesimal_leibniz T x y

private lemma tau_fixed_conj_comm {T : SO44TrialityTriple} (hT : trialityTau T = T) (x : VZ) :
    ZornVectorMatrix.conj (T.1.1.1 (ZornVectorMatrix.conj x)) = T.1.1.1 x := by
  have hc := tau_fixed_eq_components hT
  have hleib := triality_leibniz_apply T
  have h1conj : ZornVectorMatrix.conj (ZornVectorMatrix.one (R := ℝ)) = ZornVectorMatrix.one := by
    ext <;> simp [ZornVectorMatrix.conj, ZornVectorMatrix.one]
  have h11 : ZornVectorMatrix.conj (T.1.1.1 ZornVectorMatrix.one) =
      (2 : ℝ) • T.1.1.1 ZornVectorMatrix.one := by
    have h := hleib ZornVectorMatrix.one ZornVectorMatrix.one
    rw [hc.1, hc.2] at h
    simp only [ZornVectorMatrix.one_mul, ZornVectorMatrix.mul_one] at h
    rw [h1conj] at h
    change ZornVectorMatrix.conj (T.1.1.1 ZornVectorMatrix.one) =
      T.1.1.1 ZornVectorMatrix.one + T.1.1.1 ZornVectorMatrix.one at h
    rwa [← two_smul ℝ] at h
  have h1back : T.1.1.1 ZornVectorMatrix.one = (4 : ℝ) • T.1.1.1 ZornVectorMatrix.one := by
    have h := congrArg ZornVectorMatrix.conj h11
    rw [ZornVectorMatrix.conj_conj] at h
    change T.1.1.1 ZornVectorMatrix.one =
      ZornVectorMatrix.conj (ZornVectorMatrix.smul (2 : ℝ) (T.1.1.1 ZornVectorMatrix.one)) at h
    rw [ZornVectorMatrix.conj_smul] at h
    change T.1.1.1 ZornVectorMatrix.one =
      (2 : ℝ) • ZornVectorMatrix.conj (T.1.1.1 ZornVectorMatrix.one) at h
    rw [h11, smul_smul] at h
    norm_num at h
    exact h
  have h1zero : T.1.1.1 ZornVectorMatrix.one = 0 := by
    have h3 : (3 : ℝ) • T.1.1.1 ZornVectorMatrix.one = 0 := by
      have hs : (4 : ℝ) • T.1.1.1 ZornVectorMatrix.one - T.1.1.1 ZornVectorMatrix.one =
          (3 : ℝ) • T.1.1.1 ZornVectorMatrix.one := by
        rw [show (4 : ℝ) = 3 + 1 by norm_num, add_smul, one_smul]
        abel
      rw [← h1back, sub_self] at hs
      exact hs.symm
    exact (smul_eq_zero.mp h3).resolve_left (by norm_num)
  have hx := hleib x ZornVectorMatrix.one
  rw [hc.1, hc.2, ZornVectorMatrix.mul_one, ZornVectorMatrix.mul_one, h1zero] at hx
  have hmz : ∀ a : VZ, ZornVectorMatrix.mul a 0 = 0 := fun a => ZornVectorMatrix.mul_zero a
  rw [hmz, add_zero] at hx
  exact hx

/-- Every `τ`-fixed triality triple is automatically fixed by all of `S₃`. -/
theorem tau_fixed_implies_s3_fixed {T : SO44TrialityTriple} (hT : trialityTau T = T) :
    T ∈ trialityFixedSubalgebra := by
  rw [mem_triality_fixed_subalgebra_iff_tau_sigma]
  refine ⟨hT, ?_⟩
  have hc := tau_fixed_eq_components hT
  have hconj : conjSO44 T.1.1 = T.1.1 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact tau_fixed_conj_comm hT x
  apply Subtype.ext
  apply Prod.ext
  · exact hconj
  · apply Prod.ext
    · change conjSO44 T.1.2.2 = T.1.2.1
      rw [hc.2, hconj, hc.1]
    · change conjSO44 T.1.2.1 = T.1.2.2
      rw [hc.1, hconj, hc.2]

private def tauFixedToVDer (T : SO44TrialityTriple) (hT : trialityTau T = T) : VDer where
  toFun := T.1.1.1
  map_add' := T.1.1.1.map_add
  map_smul' := T.1.1.1.map_smul
  map_mul' x y := by
    have hc := tau_fixed_eq_components hT
    have hleib := so44TrialityToInfinitesimal_leibniz T x y
    dsimp [infinitesimalTrialityLeibniz, so44TrialityToInfinitesimal] at hleib
    rw [hc.1, hc.2] at hleib
    have hcomm := tau_fixed_conj_comm hT (ZornVectorMatrix.mul x y)
    exact hcomm.symm.trans hleib

/-- Explicit Lie algebra isomorphism `trialityFixedSubalgebra ≃ₗ⁅ℝ⁆ VDer`. -/
def trialityFixedEquivVDer : trialityFixedSubalgebra ≃ₗ⁅ℝ⁆ VDer where
  toFun T := tauFixedToVDer T.1 ((mem_triality_fixed_subalgebra_iff_tau_sigma T.1).mp T.2).1
  invFun D := ⟨vderToTrialityTriple D, vderToTrialityTriple_mem_fixed D⟩
  left_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    have hc := tau_fixed_eq_components
      ((mem_triality_fixed_subalgebra_iff_tau_sigma T.1).mp T.2).1
    apply Prod.ext
    · apply Subtype.ext; apply LinearMap.ext; intro x; rfl
    · apply Prod.ext
      · rw [hc.1]; apply Subtype.ext; apply LinearMap.ext; intro x; rfl
      · rw [hc.2]; apply Subtype.ext; apply LinearMap.ext; intro x; rfl
  right_inv D := by
    apply ZornVectorMatrix.Derivation.ext
    intro x
    rfl
  map_add' T U := by
    apply ZornVectorMatrix.Derivation.ext
    intro x
    rfl
  map_smul' r T := by
    apply ZornVectorMatrix.Derivation.ext
    intro x
    rfl
  map_lie' {T U} := by
    apply ZornVectorMatrix.Derivation.ext
    intro x
    change T.1.1.1.1 (U.1.1.1.1 x) - U.1.1.1.1 (T.1.1.1.1 x) = _
    rfl

/-- Flag 4 main isomorphism: `so(4,4)^{S₃} ≃ₗ⁅ℝ⁆ canonicalZornDerivations` (`g_{2(2)}`). -/
def trialityFixedEquivG2 : trialityFixedSubalgebra ≃ₗ⁅ℝ⁆ canonicalZornDerivations :=
  trialityFixedEquivVDer.trans vectorCanonicalLieEquiv

theorem finrank_triality_fixed_subalgebra :
    Module.finrank ℝ ↥trialityFixedSubalgebra = 14 := by
  rw [trialityFixedEquivG2.toLinearEquiv.finrank_eq]
  exact real_split_g2_derivation_finrank

/-- Refutation of Flag 4 false claim: `τ` and `σ` act nontrivially on `SO44TrialityTriple`. -/
theorem triality_outer_not_fixed_witness :
    (trialityTau trialityOuterWitness ≠ trialityOuterWitness) ∧
    (trialitySigma trialityOuterWitness ≠ trialityOuterWitness) ∧
    (trialityOuterWitness ∉ trialityFixedSubalgebra) := by
  have htau : trialityTau trialityOuterWitness ≠ trialityOuterWitness := by
    intro h
    have h0 := congrArg (fun T : SO44TrialityTriple =>
      T.1.1.1 (T.1.1.1 (ZornVectorMatrix.U 1))) h
    have hout := trialityOuterWitness_is_outer
    have hleft : trialityOuterWitness.1.1.1 (ZornVectorMatrix.U 1) = 0 := hout.1
    have hright : (trialityTau trialityOuterWitness).1.1.1
        ((trialityTau trialityOuterWitness).1.1.1 (ZornVectorMatrix.U 1)) =
        -(1 / 4 : ℝ) • ZornVectorMatrix.U 1 := hout.2
    rw [hleft, map_zero, hright] at h0
    have h1 : (-(1 / 4 : ℝ) • (ZornVectorMatrix.U 1 : VZ)).v 1 = (0 : VZ).v 1 :=
      congrArg (fun z : VZ => z.v 1) h0
    change -(1 / 4 : ℝ) * 1 = (0 : ℝ) at h1
    norm_num at h1
  have hsig : trialitySigma trialityOuterWitness ≠ trialityOuterWitness := by
    intro h
    have h0 := congrArg (fun T : SO44TrialityTriple => (T.1.1.1 ZornVectorMatrix.one).v 0) h
    have hsmul_v : ∀ (r : ℝ) (x : VZ) (i : Fin 3), (r • x).v i = r * x.v i := fun _ _ _ => rfl
    have hsub_v : ∀ (x y : VZ) (i : Fin 3), (x - y).v i = x.v i - y.v i := fun _ _ _ => rfl
    have hconj_v : ∀ (x : VZ) (i : Fin 3), (ZornVectorMatrix.conj x).v i = -x.v i :=
      fun _ _ => rfl
    have hleft : ((trialitySigma trialityOuterWitness).1.1.1 ZornVectorMatrix.one).v 0 = 1 := by
      change (ZornVectorMatrix.conj ((1 / 2 : ℝ) •
          (zornBilin44 (⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩ : VZ)
            (ZornVectorMatrix.conj ZornVectorMatrix.one) • ZornVectorMatrix.one -
          zornBilin44 ZornVectorMatrix.one
            (ZornVectorMatrix.conj ZornVectorMatrix.one) •
            (⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩ : VZ)))).v 0 = 1
      rw [hconj_v, hsmul_v, hsub_v, hsmul_v, hsmul_v]
      simp [zornBilin44, ZornVectorMatrix.conj, ZornVectorMatrix.one,
        ZornVectorMatrix.mul, ZornVectorMatrix.trace, ZornVec3.dot, Matrix.cons_val_zero]
    have hright : (trialityOuterWitness.1.1.1 ZornVectorMatrix.one).v 0 = -1 := by
      change ((1 / 2 : ℝ) •
          (zornBilin44 (⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩ : VZ) ZornVectorMatrix.one •
            ZornVectorMatrix.one -
          zornBilin44 ZornVectorMatrix.one ZornVectorMatrix.one •
            (⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩ : VZ))).v 0 = -1
      rw [hsmul_v, hsub_v, hsmul_v, hsmul_v]
      simp [zornBilin44, ZornVectorMatrix.conj, ZornVectorMatrix.one,
        ZornVectorMatrix.mul, ZornVectorMatrix.trace, ZornVec3.dot, Matrix.cons_val_zero]
    rw [hleft, hright] at h0
    norm_num at h0
  refine ⟨htau, hsig, fun hmem => ?_⟩
  exact htau ((mem_triality_fixed_subalgebra_iff_tau_sigma _).mp hmem).1

/-- `trialityTau` is genuinely outer: no linear equivalence of `8_v` conjugates
`trialityOuterWitness.A_v` to `(trialityTau trialityOuterWitness).A_v`. -/
theorem triality_tau_not_inner :
    ∀ P : VZ ≃ₗ[ℝ] VZ,
      P.toLinearMap.comp (trialityOuterWitness.1.1.1.comp P.symm.toLinearMap) ≠
        (trialityTau trialityOuterWitness).1.1.1 := by
  intro P h
  have h1 := congrArg (fun f : Module.End ℝ VZ => f (f (P (ZornVectorMatrix.U 1)))) h
  have hout1 : trialityOuterWitness.1.1.1 (ZornVectorMatrix.U 1) = 0 :=
    trialityOuterWitness_is_outer.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    hout1, map_zero] at h1
  have h2 : (trialityTau trialityOuterWitness).1.1.1
      ((trialityTau trialityOuterWitness).1.1.1 (P (ZornVectorMatrix.U 1))) =
      -(1 / 4 : ℝ) • P (ZornVectorMatrix.U 1) := by
    let u : VZ := ⟨0, ![1, 0, 0], ![-1, 0, 0], 0⟩
    have hmul : ∀ z : VZ, ZornVectorMatrix.mul u (ZornVectorMatrix.mul u z) = -z := by
      intro z
      apply ZornVectorMatrix.ext
      · simp [u, ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.dot, Fin.sum_univ_three]
      · funext i; fin_cases i <;>
          simp [u, ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.cross, ZornVec3.dot,
            Fin.sum_univ_three]
      · funext i; fin_cases i <;>
          simp [u, ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.cross, ZornVec3.dot,
            Fin.sum_univ_three]
      · simp [u, ZornVectorMatrix.mul, ZornVectorMatrix.neg, ZornVec3.dot, Fin.sum_univ_three]
    have hms : ∀ (r : ℝ) (a b : VZ),
        ZornVectorMatrix.mul a (r • b) = r • ZornVectorMatrix.mul a b := by
      intro r a b
      apply ZornVectorMatrix.ext
      · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
      · funext i; fin_cases i <;>
          simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
      · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
    change (1 / 2 : ℝ) • ZornVectorMatrix.mul u
        ((1 / 2 : ℝ) • ZornVectorMatrix.mul u (P (ZornVectorMatrix.U 1))) =
      -(1 / 4 : ℝ) • P (ZornVectorMatrix.U 1)
    rw [hms, hmul]
    apply ZornVectorMatrix.ext
    · change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * -(P (ZornVectorMatrix.U 1)).a) =
        -(1 / 4 : ℝ) * (P (ZornVectorMatrix.U 1)).a; ring
    · funext i
      change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * -(P (ZornVectorMatrix.U 1)).v i) =
        -(1 / 4 : ℝ) * (P (ZornVectorMatrix.U 1)).v i; ring
    · funext i
      change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * -(P (ZornVectorMatrix.U 1)).w i) =
        -(1 / 4 : ℝ) * (P (ZornVectorMatrix.U 1)).w i; ring
    · change (1 / 2 : ℝ) * ((1 / 2 : ℝ) * -(P (ZornVectorMatrix.U 1)).b) =
        -(1 / 4 : ℝ) * (P (ZornVectorMatrix.U 1)).b; ring
  rw [h2] at h1
  have h1' : (-(1 / 4 : ℝ)) • P (ZornVectorMatrix.U 1) = 0 := h1.symm
  have hpz : P (ZornVectorMatrix.U 1) = 0 :=
    (smul_eq_zero.mp h1').resolve_left (by norm_num)
  have hu0 : (ZornVectorMatrix.U 1 : VZ) = 0 := P.injective (hpz.trans (map_zero P).symm)
  have hv1 := congrArg (fun z : VZ => z.v 1) hu0
  simp [ZornVectorMatrix.U, ZornVec3.basis, ZornVectorMatrix.zero] at hv1

end TrialityS3AndFixedSubalgebra

section SO44LeviTrialityLift

private def v44ToFin10Aligned : V44 →ₗ[ℝ] (Fin 10 → ℝ) where
  toFun w i :=
    if i = 1 then w.1 1
    else if i = 2 then w.1 2
    else if i = 3 then w.1 3
    else if i = 4 then w.1 0
    else if i = 6 then w.2 0
    else if i = 7 then w.2 1
    else if i = 8 then w.2 2
    else if i = 9 then w.2 3
    else 0
  map_add' _ _ := by funext i; fin_cases i <;> simp
  map_smul' _ _ := by funext i; fin_cases i <;> simp

private def fin10ToV44Aligned : (Fin 10 → ℝ) →ₗ[ℝ] V44 where
  toFun x := (![x 4, x 1, x 2, x 3], ![x 6, x 7, x 8, x 9])
  map_add' _ _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> simp
  map_smul' _ _ := by apply Prod.ext <;> funext i <;> fin_cases i <;> simp

private lemma fin10ToV44Aligned_v44ToFin10Aligned (w : V44) :
    fin10ToV44Aligned (v44ToFin10Aligned w) = w := by
  apply Prod.ext <;> funext i <;> fin_cases i <;> simp [fin10ToV44Aligned, v44ToFin10Aligned]

private lemma v44ToFin10Aligned_mem_S44_zero {w : V44} {i : Fin 10} (hi : i ∉ S44) :
    v44ToFin10Aligned w i = 0 := by
  fin_cases i <;> simp [S44, v44ToFin10Aligned] at hi ⊢

private def mat10OfV44End : Module.End ℝ V44 →ₗ⁅ℝ⁆ Matrix (Fin 10) (Fin 10) ℝ where
  toFun T := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))
    (v44ToFin10Aligned.comp (T.comp fin10ToV44Aligned))
  map_add' T U := by
    rw [← map_add]
    congr 1
    apply LinearMap.ext; intro x; simp
  map_smul' r T := by
    rw [← map_smul]
    congr 1
    apply LinearMap.ext; intro x; simp
  map_lie' {T U} := by
    rw [LieRing.of_associative_ring_bracket, LieRing.of_associative_ring_bracket]
    have hcomp : v44ToFin10Aligned.comp ((T * U - U * T).comp fin10ToV44Aligned) =
        (v44ToFin10Aligned.comp (T.comp fin10ToV44Aligned)) *
          (v44ToFin10Aligned.comp (U.comp fin10ToV44Aligned)) -
        (v44ToFin10Aligned.comp (U.comp fin10ToV44Aligned)) *
          (v44ToFin10Aligned.comp (T.comp fin10ToV44Aligned)) := by
      apply LinearMap.ext; intro x
      change v44ToFin10Aligned (T (U (fin10ToV44Aligned x)) - U (T (fin10ToV44Aligned x))) =
        v44ToFin10Aligned (T (fin10ToV44Aligned (v44ToFin10Aligned (U (fin10ToV44Aligned x))))) -
        v44ToFin10Aligned (U (fin10ToV44Aligned (v44ToFin10Aligned (T (fin10ToV44Aligned x)))))
      rw [fin10ToV44Aligned_v44ToFin10Aligned, fin10ToV44Aligned_v44ToFin10Aligned, map_sub]
    change LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 10))
        (v44ToFin10Aligned.comp ((T * U - U * T).comp fin10ToV44Aligned)) = _
    rw [hcomp, map_sub, map_mul, map_mul]

private lemma q44_polar_apply (u v : V44) :
    QuadraticMap.polar Q44 u v =
      2 * ((∑ i : Fin 4, u.1 i * v.1 i) - (∑ j : Fin 4, u.2 j * v.2 j)) := by
  simp only [QuadraticMap.polar, Q44_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    Fin.sum_univ_four]
  ring

private lemma zornBilin44_v44ToZorn (u v : V44) :
    zornBilin44 (v44ToZorn u) (v44ToZorn v) = QuadraticMap.polar Q44 u v := by
  have hpol : ∀ x y : VZ,
      zornBilin44 x y = ZornVectorMatrix.norm (x + y) - ZornVectorMatrix.norm x - ZornVectorMatrix.norm y := by
    intro x y
    simp [zornBilin44, ZornVectorMatrix.norm, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
      ZornVectorMatrix.trace, ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [hpol, ← map_add, v44ToZorn_norm, v44ToZorn_norm, v44ToZorn_norm]
  rfl

private lemma polar_Q44_fin10ToV44 (b : Fin 10) (u : V44) :
    QuadraticMap.polar Q44 u (fin10ToV44Aligned (Pi.single b 1)) =
      2 * sign55 b * v44ToFin10Aligned u b := by
  fin_cases b <;>
    simp [q44_polar_apply, fin10ToV44Aligned, v44ToFin10Aligned, sign55, Fin.sum_univ_four]

private def zornEndToV44End : Module.End ℝ VZ ≃ₗ⁅ℝ⁆ Module.End ℝ V44 where
  toFun A := v44ToZorn.symm.toLinearMap.comp (A.comp v44ToZorn.toLinearMap)
  invFun T := v44ToZorn.toLinearMap.comp (T.comp v44ToZorn.symm.toLinearMap)
  left_inv A := by apply LinearMap.ext; intro x; simp
  right_inv T := by apply LinearMap.ext; intro v; simp
  map_add' A B := by
    apply LinearMap.ext; intro v
    change v44ToZorn.symm (A (v44ToZorn v) + B (v44ToZorn v)) = _
    rw [map_add]
    rfl
  map_smul' r A := by
    apply LinearMap.ext; intro v
    change v44ToZorn.symm (r • A (v44ToZorn v)) = _
    rw [map_smul]
    rfl
  map_lie' {A B} := by
    apply LinearMap.ext; intro v
    simp [LieRing.of_associative_ring_bracket]

private lemma v44ToFin10Aligned_fin10ToV44Aligned (x : Fin 10 → ℝ) (k : Fin 10) :
    v44ToFin10Aligned (fin10ToV44Aligned x) k = if k ∈ S44 then x k else 0 := by
  fin_cases k <;> simp [S44, v44ToFin10Aligned, fin10ToV44Aligned]

/-- Lie algebra isomorphism `so44ZornLie ≃ₗ⁅ℝ⁆ so44LeviSubalgebra`. -/
def so44ZornEquivLevi : so44ZornLie ≃ₗ⁅ℝ⁆ so44LeviSubalgebra where
  toFun A := ⟨mat10OfV44End (zornEndToV44End A.1), by
    refine ⟨?_, ?_⟩
    · rw [isSO55KreinMatrix_iff_entry]
      intro i j
      have hskew := A.2 (v44ToZorn (fin10ToV44Aligned (Pi.single i 1)))
        (v44ToZorn (fin10ToV44Aligned (Pi.single j 1)))
      have hp1 : zornBilin44 (A.1 (v44ToZorn (fin10ToV44Aligned (Pi.single i 1))))
          (v44ToZorn (fin10ToV44Aligned (Pi.single j 1))) =
          QuadraticMap.polar Q44 (zornEndToV44End A.1 (fin10ToV44Aligned (Pi.single i 1)))
            (fin10ToV44Aligned (Pi.single j 1)) := by
        rw [← zornBilin44_v44ToZorn]
        simp [zornEndToV44End]
      have hp2 : zornBilin44 (v44ToZorn (fin10ToV44Aligned (Pi.single i 1)))
          (A.1 (v44ToZorn (fin10ToV44Aligned (Pi.single j 1)))) =
          QuadraticMap.polar Q44 (fin10ToV44Aligned (Pi.single i 1))
            (zornEndToV44End A.1 (fin10ToV44Aligned (Pi.single j 1))) := by
        rw [← zornBilin44_v44ToZorn]
        simp [zornEndToV44End]
      rw [hp1, hp2] at hskew
      have he1 : QuadraticMap.polar Q44
          (zornEndToV44End A.1 (fin10ToV44Aligned (Pi.single i 1)))
          (fin10ToV44Aligned (Pi.single j 1)) =
          2 * sign55 j * (mat10OfV44End (zornEndToV44End A.1)) j i := by
        rw [polar_Q44_fin10ToV44 j]
        simp [mat10OfV44End, LinearMap.toMatrixAlgEquiv_apply]
      have he2 : QuadraticMap.polar Q44 (fin10ToV44Aligned (Pi.single i 1))
          (zornEndToV44End A.1 (fin10ToV44Aligned (Pi.single j 1))) =
          2 * sign55 i * (mat10OfV44End (zornEndToV44End A.1)) i j := by
        rw [QuadraticMap.polar_comm, polar_Q44_fin10ToV44 i]
        simp [mat10OfV44End, LinearMap.toMatrixAlgEquiv_apply]
      rw [he1, he2] at hskew
      linear_combination (1 / 2 : ℝ) * hskew
    · intro i j hij
      simp only [mat10OfV44End, LieHom.coe_mk, LinearMap.toMatrixAlgEquiv_apply,
        LinearMap.comp_apply, Pi.basisFun_repr, Pi.basisFun_apply]
      rcases hij with hi | hj
      · exact v44ToFin10Aligned_mem_S44_zero hi
      · have h0 : fin10ToV44Aligned (Pi.single j (1 : ℝ)) = 0 := by
          fin_cases j <;> simp [S44, fin10ToV44Aligned] at hj ⊢
        rw [h0, map_zero, map_zero, Pi.zero_apply]⟩
  invFun M := ⟨zornEndToV44End.symm
      (fin10ToV44Aligned.comp (((Matrix.toLin (Pi.basisFun ℝ (Fin 10))
        (Pi.basisFun ℝ (Fin 10)) M.1)).comp v44ToFin10Aligned)), by
    intro x y
    obtain ⟨u, rfl⟩ := v44ToZorn.surjective x
    obtain ⟨v, rfl⟩ := v44ToZorn.surjective y
    have htolin : ∀ w : Fin 10 → ℝ,
        (Matrix.toLin (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) M.1) w = M.1 *ᵥ w := by
      intro w; ext k
      rw [Matrix.toLin_apply, show ⇑((Pi.basisFun ℝ (Fin 10)).repr w) = w from rfl]
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hsy : ∀ T : Module.End ℝ V44, ∀ w : V44,
        zornEndToV44End.symm T (v44ToZorn w) = v44ToZorn (T w) := by
      intro T w; dsimp [zornEndToV44End]; simp
    have hs1 : zornEndToV44End.symm (fin10ToV44Aligned.comp (((Matrix.toLin
        (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) M.1)).comp v44ToFin10Aligned))
        (v44ToZorn u) =
        v44ToZorn (fin10ToV44Aligned (M.1 *ᵥ v44ToFin10Aligned u)) := by
      rw [hsy]
      dsimp only [LinearMap.comp_apply]
      rw [htolin]
    have hs2 : zornEndToV44End.symm (fin10ToV44Aligned.comp (((Matrix.toLin
        (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) M.1)).comp v44ToFin10Aligned))
        (v44ToZorn v) =
        v44ToZorn (fin10ToV44Aligned (M.1 *ᵥ v44ToFin10Aligned v)) := by
      rw [hsy]
      dsimp only [LinearMap.comp_apply]
      rw [htolin]
    rw [hs1, hs2, zornBilin44_v44ToZorn, zornBilin44_v44ToZorn, q44_polar_apply, q44_polar_apply]
    have hsum10 : ∀ f : Fin 10 → ℝ,
        (∑ k : Fin 10, f k) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
      intro f
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + 0))))))))) = _
      ring
    have hsig : sign55 0 = 1 ∧ sign55 1 = 1 ∧ sign55 2 = 1 ∧ sign55 3 = 1 ∧ sign55 4 = 1 ∧
        sign55 5 = -1 ∧ sign55 6 = -1 ∧ sign55 7 = -1 ∧ sign55 8 = -1 ∧ sign55 9 = -1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [sign55]
    have hsum_gen : ∀ x : Fin 10 → ℝ, ∀ w₂ : V44,
        (∑ i : Fin 4, (fin10ToV44Aligned x).1 i * w₂.1 i) -
          (∑ j : Fin 4, (fin10ToV44Aligned x).2 j * w₂.2 j) =
        ∑ k : Fin 10, sign55 k * x k * v44ToFin10Aligned w₂ k := by
      intro x w₂
      rw [hsum10, hsig.1, hsig.2.1, hsig.2.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1,
        hsig.2.2.2.2.2.1, hsig.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.1,
        hsig.2.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.2.2]
      simp only [Fin.sum_univ_four, Fin.isValue, fin10ToV44Aligned, v44ToFin10Aligned]
      norm_num
      ring
    have hsum2_gen : ∀ w₁ : V44, ∀ x : Fin 10 → ℝ,
        (∑ i : Fin 4, w₁.1 i * (fin10ToV44Aligned x).1 i) -
          (∑ j : Fin 4, w₁.2 j * (fin10ToV44Aligned x).2 j) =
        ∑ k : Fin 10, sign55 k * v44ToFin10Aligned w₁ k * x k := by
      intro w₁ x
      rw [hsum10, hsig.1, hsig.2.1, hsig.2.2.1, hsig.2.2.2.1, hsig.2.2.2.2.1,
        hsig.2.2.2.2.2.1, hsig.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.1,
        hsig.2.2.2.2.2.2.2.2.1, hsig.2.2.2.2.2.2.2.2.2]
      simp only [Fin.sum_univ_four, Fin.isValue, fin10ToV44Aligned, v44ToFin10Aligned]
      norm_num
      ring
    rw [hsum_gen (M.1 *ᵥ v44ToFin10Aligned u) v, hsum2_gen u (M.1 *ᵥ v44ToFin10Aligned v)]
    have hskew := (isSO55KreinMatrix_iff_entry M.1).mp M.2.1
    simp only [Matrix.mulVec, dotProduct]
    have hcomb :
        (∑ k : Fin 10, sign55 k * (∑ l : Fin 10, M.1 k l * v44ToFin10Aligned u l) *
            v44ToFin10Aligned v k) +
          (∑ k : Fin 10, sign55 k * v44ToFin10Aligned u k *
            (∑ l : Fin 10, M.1 k l * v44ToFin10Aligned v l)) =
        ∑ k : Fin 10, ∑ l : Fin 10,
          (M.1 l k * sign55 l + sign55 k * M.1 k l) *
            v44ToFin10Aligned u k * v44ToFin10Aligned v l := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k l => sign55 k * (M.1 k l * v44ToFin10Aligned u l) * v44ToFin10Aligned v k)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    have hzero : (∑ k : Fin 10, ∑ l : Fin 10,
        (M.1 l k * sign55 l + sign55 k * M.1 k l) *
          v44ToFin10Aligned u k * v44ToFin10Aligned v l) = 0 := by
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
      rw [hskew k l, MulZeroClass.zero_mul, MulZeroClass.zero_mul]
    rw [← _root_.mul_add, hcomb, hzero, MulZeroClass.mul_zero]⟩
  left_inv A := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    obtain ⟨w, rfl⟩ := v44ToZorn.surjective x
    have hsy : ∀ T : Module.End ℝ V44, ∀ v : V44,
        zornEndToV44End.symm T (v44ToZorn v) = v44ToZorn (T v) := by
      intro T v; dsimp [zornEndToV44End]; simp
    have htolin : ∀ M : Matrix (Fin 10) (Fin 10) ℝ, ∀ y : Fin 10 → ℝ,
        (Matrix.toLin (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) M) y = M *ᵥ y := by
      intro M y; ext k
      rw [Matrix.toLin_apply, show ⇑((Pi.basisFun ℝ (Fin 10)).repr y) = y from rfl]
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    have hl : ∀ T : Module.End ℝ V44,
        Matrix.toLin (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) (mat10OfV44End T) =
          v44ToFin10Aligned.comp (T.comp fin10ToV44Aligned) := by
      intro T
      apply LinearMap.ext; intro y; ext k
      rw [htolin]
      simp only [Matrix.mulVec, dotProduct, mat10OfV44End, LieHom.coe_mk,
        LinearMap.toMatrixAlgEquiv_apply, LinearMap.comp_apply, Pi.basisFun_repr,
        Pi.basisFun_apply]
      conv_rhs => rw [pi_eq_sum_univ y]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_comm, show (fun j_1 => if j = j_1 then (1 : ℝ) else 0) = Pi.single j 1 from by
        funext j_1; simp [Pi.single_apply, eq_comm]]
    change zornEndToV44End.symm (fin10ToV44Aligned.comp ((Matrix.toLin (Pi.basisFun ℝ (Fin 10))
      (Pi.basisFun ℝ (Fin 10)) (mat10OfV44End (zornEndToV44End A.1))).comp v44ToFin10Aligned))
      (v44ToZorn w) = A.1 (v44ToZorn w)
    rw [hsy]
    dsimp only [LinearMap.comp_apply]
    rw [hl (zornEndToV44End A.1)]
    simp only [LinearMap.comp_apply, fin10ToV44Aligned_v44ToFin10Aligned]
    dsimp [zornEndToV44End]
    simp
  right_inv M := by
    apply Subtype.ext
    ext i j
    have hzz : ∀ (T : Module.End ℝ V44) (w : V44),
        zornEndToV44End (zornEndToV44End.symm T) w = T w :=
      fun T w => congrArg (fun f : Module.End ℝ V44 => f w) (zornEndToV44End.apply_symm_apply T)
    have htolin : ∀ w : Fin 10 → ℝ,
        (Matrix.toLin (Pi.basisFun ℝ (Fin 10)) (Pi.basisFun ℝ (Fin 10)) M.1) w = M.1 *ᵥ w := by
      intro w; ext k
      rw [Matrix.toLin_apply, show ⇑((Pi.basisFun ℝ (Fin 10)).repr w) = w from rfl]
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    simp only [mat10OfV44End, LieHom.coe_mk, LinearMap.toMatrixAlgEquiv_apply,
      LinearMap.comp_apply, Pi.basisFun_repr, Pi.basisFun_apply]
    rw [hzz]
    dsimp only [LinearMap.comp_apply]
    rw [htolin]
    by_cases hi : i ∈ S44
    · by_cases hj : j ∈ S44
      · have hpj : v44ToFin10Aligned (fin10ToV44Aligned (Pi.single j (1 : ℝ))) = Pi.single j 1 := by
          ext k
          rw [v44ToFin10Aligned_fin10ToV44Aligned]
          by_cases hk : k ∈ S44
          · simp [hk]
          · simp only [hk, ↓reduceIte, Pi.single_apply]
            symm; rw [ite_eq_right_iff]; intro hkj; subst hkj; exact absurd hj hk
        rw [hpj, v44ToFin10Aligned_fin10ToV44Aligned, ite_eq_left_iff.mpr (fun h => absurd hi h)]
        simp [Matrix.mulVec_single]
      · have h0 : fin10ToV44Aligned (Pi.single j (1 : ℝ)) = 0 := by
          fin_cases j <;> try (simp [S44] at hj)
          all_goals (apply Prod.ext <;> funext k <;> fin_cases k <;> simp [fin10ToV44Aligned])
        rw [h0, map_zero, Matrix.mulVec_zero, map_zero, map_zero, Pi.zero_apply]
        exact (M.2.2 i j (Or.inr hj)).symm
    · rw [v44ToFin10Aligned_mem_S44_zero hi]
      exact (M.2.2 i j (Or.inl hi)).symm
  map_add' A B := by
    apply Subtype.ext
    change mat10OfV44End (zornEndToV44End (A.1 + B.1)) =
      mat10OfV44End (zornEndToV44End A.1) + mat10OfV44End (zornEndToV44End B.1)
    rw [map_add, map_add]
  map_smul' r A := by
    apply Subtype.ext
    change mat10OfV44End (zornEndToV44End (r • A.1)) =
      r • mat10OfV44End (zornEndToV44End A.1)
    rw [map_smul, map_smul]
  map_lie' {A B} := by
    apply Subtype.ext
    change mat10OfV44End (zornEndToV44End ⁅A.1, B.1⁆) =
      ⁅mat10OfV44End (zornEndToV44End A.1), mat10OfV44End (zornEndToV44End B.1)⁆
    rw [LieEquiv.map_lie, LieHom.map_lie]

theorem finrank_so44_zorn_lie : Module.finrank ℝ ↥so44ZornLie = 28 := by
  rw [LinearEquiv.finrank_eq so44ZornEquivLevi.toLinearEquiv]
  exact so44LeviSubalgebra_finrank

private lemma zvm_conj_add (x y : VZ) :
    ZornVectorMatrix.conj (x + y) = ZornVectorMatrix.conj x + ZornVectorMatrix.conj y :=
  ZornVectorMatrix.conj_add x y

private lemma zvm_conj_sub (x y : VZ) :
    ZornVectorMatrix.conj (x - y) = ZornVectorMatrix.conj x - ZornVectorMatrix.conj y :=
  ZornVectorMatrix.conj_sub x y

private lemma zvm_conj_smul (r : ℝ) (x : VZ) :
    ZornVectorMatrix.conj (r • x) = r • ZornVectorMatrix.conj x :=
  ZornVectorMatrix.conj_smul r x

private lemma zvm_add_mul (x y z : VZ) :
    ZornVectorMatrix.mul (x + y) z = ZornVectorMatrix.mul x z + ZornVectorMatrix.mul y z :=
  ZornVectorMatrix.add_mul x y z

private lemma zvm_mul_add (x y z : VZ) :
    ZornVectorMatrix.mul x (y + z) = ZornVectorMatrix.mul x y + ZornVectorMatrix.mul x z :=
  ZornVectorMatrix.mul_add x y z

private lemma zvm_sub_mul (x y z : VZ) :
    ZornVectorMatrix.mul (x - y) z = ZornVectorMatrix.mul x z - ZornVectorMatrix.mul y z :=
  ZornVectorMatrix.sub_mul x y z

private lemma zvm_mul_sub (x y z : VZ) :
    ZornVectorMatrix.mul x (y - z) = ZornVectorMatrix.mul x y - ZornVectorMatrix.mul x z :=
  ZornVectorMatrix.mul_sub x y z

private lemma zvm_smul_mul (r : ℝ) (x y : VZ) :
    ZornVectorMatrix.mul (r • x) y = r • ZornVectorMatrix.mul x y :=
  ZornVectorMatrix.smul_mul r x y

private lemma zvm_mul_smul (r : ℝ) (x y : VZ) :
    ZornVectorMatrix.mul x (r • y) = r • ZornVectorMatrix.mul x y := by
  apply ZornVectorMatrix.ext
  · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring
  · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
  · funext i; fin_cases i <;> simp [ZornVectorMatrix.mul, ZornVec3.cross] <;> ring
  · simp [ZornVectorMatrix.mul, ZornVec3.dot, Fin.sum_univ_three]; ring

private lemma zvm_trace_add (x y : VZ) :
    ZornVectorMatrix.trace (x + y) = ZornVectorMatrix.trace x + ZornVectorMatrix.trace y :=
  ZornVectorMatrix.trace_add x y

private lemma zvm_trace_sub (x y : VZ) :
    ZornVectorMatrix.trace (x - y) = ZornVectorMatrix.trace x - ZornVectorMatrix.trace y :=
  ZornVectorMatrix.trace_sub x y

private lemma zvm_trace_smul (r : ℝ) (x : VZ) :
    ZornVectorMatrix.trace (r • x) = r * ZornVectorMatrix.trace x :=
  ZornVectorMatrix.trace_smul r x

private lemma zorn_mul_conj_id (a b : VZ) :
    ZornVectorMatrix.mul a (ZornVectorMatrix.conj b) +
      ZornVectorMatrix.mul b (ZornVectorMatrix.conj a) =
      zornBilin44 a b • ZornVectorMatrix.one := by
  have h1 : ∀ x : VZ, ZornVectorMatrix.mul x (ZornVectorMatrix.conj x) =
      ZornVectorMatrix.norm x • ZornVectorMatrix.one :=
    zornCompositionAlgebra.mul_conj
  have hpol := h1 (a + b)
  rw [zvm_conj_add, zvm_add_mul, zvm_mul_add, zvm_mul_add, h1 a, h1 b] at hpol
  have hn : ZornVectorMatrix.norm (a + b) - ZornVectorMatrix.norm a - ZornVectorMatrix.norm b =
      zornBilin44 a b := by
    simp [zornBilin44, ZornVectorMatrix.norm, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
      ZornVectorMatrix.trace, ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [← hn, sub_smul, sub_smul, ← hpol]
  abel

private lemma zorn_conj_mul_id (a b : VZ) :
    ZornVectorMatrix.mul (ZornVectorMatrix.conj a) b +
      ZornVectorMatrix.mul (ZornVectorMatrix.conj b) a =
      zornBilin44 a b • ZornVectorMatrix.one := by
  have h := zorn_mul_conj_id (ZornVectorMatrix.conj a) (ZornVectorMatrix.conj b)
  simpa only [ZornVectorMatrix.conj_conj, zornBilin44_conj_both] using h

private lemma zorn_conj_mul_mul_left_polar (a b c : VZ) :
    ZornVectorMatrix.mul (ZornVectorMatrix.conj a) (ZornVectorMatrix.mul b c) +
      ZornVectorMatrix.mul (ZornVectorMatrix.conj b) (ZornVectorMatrix.mul a c) =
      zornBilin44 a b • c := by
  have h1 : ∀ x : VZ, ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.mul x c) =
      ZornVectorMatrix.norm x • c :=
    fun x => zornCompositionAlgebra.conj_mul_mul_left x c
  have hpol := h1 (a + b)
  rw [zvm_conj_add, zvm_add_mul, zvm_add_mul, zvm_mul_add, zvm_mul_add, h1 a, h1 b] at hpol
  have hn : ZornVectorMatrix.norm (a + b) - ZornVectorMatrix.norm a - ZornVectorMatrix.norm b =
      zornBilin44 a b := by
    simp [zornBilin44, ZornVectorMatrix.norm, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
      ZornVectorMatrix.trace, ZornVec3.dot, Fin.sum_univ_three]
    ring
  rw [← hn, sub_smul, sub_smul, ← hpol]
  abel

private lemma zorn_mul_conj_mul_left_polar (a b c : VZ) :
    ZornVectorMatrix.mul a (ZornVectorMatrix.mul (ZornVectorMatrix.conj b) c) +
      ZornVectorMatrix.mul b (ZornVectorMatrix.mul (ZornVectorMatrix.conj a) c) =
      zornBilin44 a b • c := by
  have h := zorn_conj_mul_mul_left_polar (ZornVectorMatrix.conj a) (ZornVectorMatrix.conj b) c
  simpa only [ZornVectorMatrix.conj_conj, zornBilin44_conj_both] using h

private lemma zornBilin44_mul_left (x y z : VZ) :
    zornBilin44 (ZornVectorMatrix.mul x y) z =
      zornBilin44 y (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) z) := by
  dsimp [zornBilin44]
  rw [zorn_trace_associator_eq, ZornVectorMatrix.trace_mul_comm x, zorn_trace_associator_eq,
    ← ZornVectorMatrix.conj_conj x, ← ZornVectorMatrix.conj_mul (ZornVectorMatrix.conj x) z,
    ZornVectorMatrix.conj_conj]

private lemma zornBilin44_mul_right (x y z : VZ) :
    zornBilin44 (ZornVectorMatrix.mul x y) z =
      zornBilin44 x (ZornVectorMatrix.mul z (ZornVectorMatrix.conj y)) := by
  dsimp [zornBilin44]
  rw [zorn_trace_associator_eq, ← ZornVectorMatrix.conj_conj y,
    ← ZornVectorMatrix.conj_mul z (ZornVectorMatrix.conj y), ZornVectorMatrix.conj_conj]

private lemma middle_moufang_polar (u x y z : VZ) :
    ZornVectorMatrix.mul (ZornVectorMatrix.mul u y) (ZornVectorMatrix.mul z x) +
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z u) =
      ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u) := by
  have hm := ZornVectorMatrix.middle_moufang (u + x) y z
  have hu := ZornVectorMatrix.middle_moufang u y z
  have hx := ZornVectorMatrix.middle_moufang x y z
  rw [zvm_add_mul, zvm_mul_add, zvm_add_mul, zvm_mul_add, zvm_mul_add,
    zvm_mul_add, zvm_add_mul, zvm_mul_add, zvm_mul_add, hu, hx] at hm
  have hcancel :
      (ZornVectorMatrix.mul (ZornVectorMatrix.mul u y) (ZornVectorMatrix.mul z x) +
        ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z u)) +
        (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u) +
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x)) =
      (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u)) +
        (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u) +
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x)) := by
    calc
      (ZornVectorMatrix.mul (ZornVectorMatrix.mul u y) (ZornVectorMatrix.mul z x) +
          ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z u)) +
          (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u) +
            ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x))
          = (ZornVectorMatrix.mul (ZornVectorMatrix.mul u y) (ZornVectorMatrix.mul z u) +
              ZornVectorMatrix.mul (ZornVectorMatrix.mul u y) (ZornVectorMatrix.mul z x)) +
            (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z u) +
              ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z x)) := by
          rw [hu, hx]; abel
      _ = ZornVectorMatrix.mul (u + x) (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) (u + x)) :=
          (ZornVectorMatrix.middle_moufang (u + x) y z).symm ▸ by
            rw [zvm_add_mul, zvm_mul_add, zvm_add_mul, zvm_mul_add, zvm_mul_add]
      _ = (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x) +
            ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u)) +
            (ZornVectorMatrix.mul u (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) u) +
              ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.mul y z) x)) := by
          rw [zvm_mul_add, zvm_add_mul, zvm_mul_add, zvm_mul_add]; abel
  exact add_right_cancel hcancel

private lemma zorn_moufang_bilin_identity (u v w x : VZ) :
    (zornBilin44 (ZornVectorMatrix.mul u (ZornVectorMatrix.mul w x) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul w u)) v) -
      (zornBilin44 (ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) u) =
    -2 * (zornBilin44 u x * zornBilin44 v (ZornVectorMatrix.conj w) -
      zornBilin44 v x * zornBilin44 u (ZornVectorMatrix.conj w)) := by
  have hlinL (a b c : VZ) : zornBilin44 (a + b) c = zornBilin44 a c + zornBilin44 b c := by
    unfold zornBilin44
    rw [zvm_add_mul, zvm_trace_add]
  have hlinR (a b c : VZ) : zornBilin44 a (b + c) = zornBilin44 a b + zornBilin44 a c := by
    rw [zornBilin44_symm a, hlinL, zornBilin44_symm b, zornBilin44_symm c]
  have hsubR (a b c : VZ) : zornBilin44 a (b - c) = zornBilin44 a b - zornBilin44 a c := by
    unfold zornBilin44
    rw [zvm_conj_sub, zvm_mul_sub, zvm_trace_sub]
  have hsmulR (a b : VZ) (r : ℝ) : zornBilin44 a (r • b) = r * zornBilin44 a b := by
    unfold zornBilin44
    rw [zvm_conj_smul, zvm_mul_smul, zvm_trace_smul]
  rw [hlinL, hlinL]
  have t1 : zornBilin44 (ZornVectorMatrix.mul u (ZornVectorMatrix.mul w x)) v =
      zornBilin44 u (ZornVectorMatrix.mul v (ZornVectorMatrix.conj (ZornVectorMatrix.mul w x))) := by
    rw [zornBilin44_mul_right]
  have t2 : zornBilin44 (ZornVectorMatrix.mul x (ZornVectorMatrix.mul w u)) v =
      zornBilin44 u (ZornVectorMatrix.mul (ZornVectorMatrix.conj w)
        (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v)) := by
    rw [zornBilin44_mul_left, zornBilin44_mul_left, zornBilin44_symm]
  have t3 : zornBilin44 (ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x)) u =
      zornBilin44 u (ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x)) :=
    zornBilin44_symm _ _
  have t4 : zornBilin44 (ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) u =
      zornBilin44 u (ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) :=
    zornBilin44_symm _ _
  rw [t1, t2, t3, t4, ZornVectorMatrix.conj_mul]
  have hid1 := zorn_mul_conj_mul_left_polar v x (ZornVectorMatrix.conj w)
  have hid2 := zorn_mul_conj_mul_left_polar v (ZornVectorMatrix.conj w) x
  rw [ZornVectorMatrix.conj_conj] at hid2
  have hid3 := zorn_conj_mul_id x v
  have hid4 := zorn_conj_mul_id v (ZornVectorMatrix.conj w)
  rw [ZornVectorMatrix.conj_conj] at hid4
  have hsum_vec :
      (ZornVectorMatrix.mul v (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj w)) +
        ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v)) -
      (ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) =
      (2 : ℝ) • (zornBilin44 v x • ZornVectorMatrix.conj w -
        zornBilin44 v (ZornVectorMatrix.conj w) • x) := by
    have hA : ZornVectorMatrix.mul v (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj w)) =
        zornBilin44 v x • ZornVectorMatrix.conj w -
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w)) :=
      eq_sub_of_add_eq hid1
    have hB : ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x) =
        zornBilin44 v (ZornVectorMatrix.conj w) • x -
          ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) x) :=
      eq_sub_of_add_eq hid2
    have hC : ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v) +
        ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) x) =
        zornBilin44 v x • ZornVectorMatrix.conj w := by
      rw [← zvm_mul_add, hid3, zvm_mul_smul, ZornVectorMatrix.mul_one, zornBilin44_symm x v]
    have hD : ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w)) +
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v) =
        zornBilin44 v (ZornVectorMatrix.conj w) • x := by
      rw [show ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w) +
          ZornVectorMatrix.mul w v =
        ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w) +
          ZornVectorMatrix.mul (ZornVectorMatrix.conj (ZornVectorMatrix.conj w)) v from by
        rw [ZornVectorMatrix.conj_conj]] at *
      rw [← zvm_mul_add]
      rw [show ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w) +
          ZornVectorMatrix.mul w v =
        ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w) +
          ZornVectorMatrix.mul (ZornVectorMatrix.conj (ZornVectorMatrix.conj w)) v from by
        rw [ZornVectorMatrix.conj_conj], hid4, zvm_mul_smul, ZornVectorMatrix.mul_one]
    rw [hA, hB]
    calc
      (zornBilin44 v x • ZornVectorMatrix.conj w -
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w)) +
          ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v)) -
        (zornBilin44 v (ZornVectorMatrix.conj w) • x -
          ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) x) +
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v))
          = zornBilin44 v x • ZornVectorMatrix.conj w - zornBilin44 v (ZornVectorMatrix.conj w) • x +
              (ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v) +
                ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) x)) -
              (ZornVectorMatrix.mul x (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.conj w)) +
                ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) := by abel
      _ = zornBilin44 v x • ZornVectorMatrix.conj w - zornBilin44 v (ZornVectorMatrix.conj w) • x +
            zornBilin44 v x • ZornVectorMatrix.conj w - zornBilin44 v (ZornVectorMatrix.conj w) • x := by
          rw [hC, hD]
      _ = (2 : ℝ) • (zornBilin44 v x • ZornVectorMatrix.conj w -
            zornBilin44 v (ZornVectorMatrix.conj w) • x) := by
          rw [smul_sub, two_smul, two_smul]; abel
  have hcomb : zornBilin44 u
        (ZornVectorMatrix.mul v (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) (ZornVectorMatrix.conj w)) +
          ZornVectorMatrix.mul (ZornVectorMatrix.conj w) (ZornVectorMatrix.mul (ZornVectorMatrix.conj x) v)) -
      zornBilin44 u
        (ZornVectorMatrix.mul v (ZornVectorMatrix.mul w x) +
          ZornVectorMatrix.mul x (ZornVectorMatrix.mul w v)) =
      zornBilin44 u ((2 : ℝ) • (zornBilin44 v x • ZornVectorMatrix.conj w -
        zornBilin44 v (ZornVectorMatrix.conj w) • x)) := by
    rw [← hsubR, hsum_vec]
  rw [hlinR, hlinR, hsmulR, hsubR, hsmulR, hsmulR] at hcomb
  linarith

private def bivectorSO44 (u v : VZ) : so44ZornLie where
  val :=
    { toFun := fun x => zornBilin44 u x • v - zornBilin44 v x • u
      map_add' x y := by
        have hlin (a p q : VZ) : zornBilin44 a (p + q) = zornBilin44 a p + zornBilin44 a q := by
          unfold zornBilin44
          rw [zvm_conj_add, zvm_mul_add, zvm_trace_add]
        rw [hlin, hlin]
        module
      map_smul' r x := by
        have hlin (a p : VZ) : zornBilin44 a (r • p) = r * zornBilin44 a p := by
          unfold zornBilin44
          rw [zvm_conj_smul, zvm_mul_smul, zvm_trace_smul]
        rw [hlin, hlin]
        simp only [RingHom.id_apply]
        module }
  property x y := by
    have hsub (a b c : VZ) : zornBilin44 (a - b) c = zornBilin44 a c - zornBilin44 b c := by
      unfold zornBilin44
      rw [zvm_sub_mul, zvm_trace_sub]
    have hsmul (a b : VZ) (r : ℝ) : zornBilin44 (r • a) b = r * zornBilin44 a b := by
      unfold zornBilin44
      rw [zvm_smul_mul, zvm_trace_smul]
    change zornBilin44 (zornBilin44 u x • v - zornBilin44 v x • u) y +
      zornBilin44 x (zornBilin44 u y • v - zornBilin44 v y • u) = 0
    rw [hsub, hsmul, hsmul, zornBilin44_symm x, hsub, hsmul, hsmul,
      zornBilin44_symm u y, zornBilin44_symm v y, zornBilin44_symm u x, zornBilin44_symm v x]
    ring

private def bivectorSpinorS (u v : VZ) : so44ZornLie where
  val :=
    { toFun := fun y =>
        (1 / 2 : ℝ) • (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.mul u y) -
          ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.mul v y))
      map_add' y₁ y₂ := by
        rw [zvm_mul_add, zvm_mul_add, zvm_mul_add, zvm_mul_add]
        module
      map_smul' r y := by
        rw [zvm_mul_smul, zvm_mul_smul, zvm_mul_smul, zvm_mul_smul]
        simp only [RingHom.id_apply]
        module }
  property x y := by
    have hstep (a b p q : VZ) :
        zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.conj b) (ZornVectorMatrix.mul a p)) q =
          zornBilin44 p (ZornVectorMatrix.mul (ZornVectorMatrix.conj a) (ZornVectorMatrix.mul b q)) := by
      rw [zornBilin44_mul_left, ZornVectorMatrix.conj_conj, zornBilin44_mul_left]
    have hsub (a b c : VZ) : zornBilin44 (a - b) c = zornBilin44 a c - zornBilin44 b c := by
      unfold zornBilin44
      rw [zvm_sub_mul, zvm_trace_sub]
    have hsmul (a b : VZ) (r : ℝ) : zornBilin44 (r • a) b = r * zornBilin44 a b := by
      unfold zornBilin44
      rw [zvm_smul_mul, zvm_trace_smul]
    change zornBilin44 ((1 / 2 : ℝ) •
        (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.mul u x) -
          ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.mul v x))) y +
      zornBilin44 x ((1 / 2 : ℝ) •
        (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.mul u y) -
          ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.mul v y))) = 0
    rw [hsmul, hsub, hstep u v x y, hstep v u x y, zornBilin44_symm x ((1 / 2 : ℝ) • _), hsmul,
      hsub, zornBilin44_symm x _, zornBilin44_symm x _]
    ring

private def bivectorSpinorC (u v : VZ) : so44ZornLie where
  val :=
    { toFun := fun z =>
        (1 / 2 : ℝ) • (ZornVectorMatrix.mul (ZornVectorMatrix.mul z u) (ZornVectorMatrix.conj v) -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul z v) (ZornVectorMatrix.conj u))
      map_add' z₁ z₂ := by
        rw [zvm_add_mul, zvm_add_mul, zvm_add_mul, zvm_add_mul]
        module
      map_smul' r z := by
        rw [zvm_smul_mul, zvm_smul_mul, zvm_smul_mul, zvm_smul_mul]
        simp only [RingHom.id_apply]
        module }
  property x y := by
    have hstep (a b p q : VZ) :
        zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul p a) (ZornVectorMatrix.conj b)) q =
          zornBilin44 p (ZornVectorMatrix.mul (ZornVectorMatrix.mul q b) (ZornVectorMatrix.conj a)) := by
      rw [zornBilin44_mul_right, ZornVectorMatrix.conj_conj, zornBilin44_mul_right]
    have hsub (a b c : VZ) : zornBilin44 (a - b) c = zornBilin44 a c - zornBilin44 b c := by
      unfold zornBilin44
      rw [zvm_sub_mul, zvm_trace_sub]
    have hsmul (a b : VZ) (r : ℝ) : zornBilin44 (r • a) b = r * zornBilin44 a b := by
      unfold zornBilin44
      rw [zvm_smul_mul, zvm_trace_smul]
    change zornBilin44 ((1 / 2 : ℝ) •
        (ZornVectorMatrix.mul (ZornVectorMatrix.mul x u) (ZornVectorMatrix.conj v) -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul x v) (ZornVectorMatrix.conj u))) y +
      zornBilin44 x ((1 / 2 : ℝ) •
        (ZornVectorMatrix.mul (ZornVectorMatrix.mul y u) (ZornVectorMatrix.conj v) -
          ZornVectorMatrix.mul (ZornVectorMatrix.mul y v) (ZornVectorMatrix.conj u))) = 0
    rw [hsmul, hsub, hstep u v x y, hstep v u x y, zornBilin44_symm x ((1 / 2 : ℝ) • _), hsmul,
      hsub, zornBilin44_symm x _, zornBilin44_symm x _]
    ring

private def bivectorTrialityLift (u v : VZ) : SO44TrialityTriple where
  val := (bivectorSO44 u v, bivectorSpinorS u v, bivectorSpinorC u v)
  property x y z := by
    have htrilin (a b c : VZ) : trialityTrilinear a b c =
        zornBilin44 a (ZornVectorMatrix.conj (ZornVectorMatrix.mul b c)) := by
      change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul a b) c) = _
      unfold zornBilin44
      rw [zorn_trace_associator_eq, ZornVectorMatrix.conj_mul, ZornVectorMatrix.conj_mul,
        ZornVectorMatrix.conj_conj, ZornVectorMatrix.conj_conj]
    have htrilin_right (a b c : VZ) : trialityTrilinear a b c =
        zornBilin44 (ZornVectorMatrix.mul a b) (ZornVectorMatrix.conj c) := by
      change ZornVectorMatrix.trace (ZornVectorMatrix.mul (ZornVectorMatrix.mul a b) c) = _
      unfold zornBilin44
      rw [ZornVectorMatrix.conj_conj]
    have hAv : trialityTrilinear ((bivectorSO44 u v).1 x) y z =
        zornBilin44 u x * zornBilin44 v (ZornVectorMatrix.conj (ZornVectorMatrix.mul y z)) -
          zornBilin44 v x * zornBilin44 u (ZornVectorMatrix.conj (ZornVectorMatrix.mul y z)) := by
      rw [htrilin]
      change zornBilin44 (zornBilin44 u x • v - zornBilin44 v x • u)
        (ZornVectorMatrix.conj (ZornVectorMatrix.mul y z)) = _
      unfold zornBilin44
      rw [zvm_sub_mul, zvm_smul_mul, zvm_smul_mul, zvm_trace_sub, zvm_trace_smul, zvm_trace_smul]
    have hS1 (a b : VZ) :
        trialityTrilinear x (ZornVectorMatrix.mul (ZornVectorMatrix.conj b)
          (ZornVectorMatrix.mul a y)) z =
        zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul a y) (ZornVectorMatrix.mul z x)) b := by
      rw [trialityTrilinear_cyclic, trialityTrilinear_cyclic, htrilin_right,
        ZornVectorMatrix.conj_mul, ZornVectorMatrix.conj_conj,
        zornBilin44_symm (ZornVectorMatrix.mul z x),
        zornBilin44_mul_left, ZornVectorMatrix.conj_conj, zornBilin44_symm b]
    have hC1 (a b : VZ) :
        trialityTrilinear x y (ZornVectorMatrix.mul (ZornVectorMatrix.mul z a)
          (ZornVectorMatrix.conj b)) =
        zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) (ZornVectorMatrix.mul z a)) b := by
      rw [htrilin_right, ZornVectorMatrix.conj_mul, ZornVectorMatrix.conj_conj,
        zornBilin44_symm (ZornVectorMatrix.mul x y),
        zornBilin44_mul_right, ZornVectorMatrix.conj_conj, zornBilin44_symm b]
    have hAs : trialityTrilinear x ((bivectorSpinorS u v).1 y) z =
        (1 / 2 : ℝ) * (zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul u y)
            (ZornVectorMatrix.mul z x)) v -
          zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul v y)
            (ZornVectorMatrix.mul z x)) u) := by
      change trialityTrilinear x ((1 / 2 : ℝ) •
          (ZornVectorMatrix.mul (ZornVectorMatrix.conj v) (ZornVectorMatrix.mul u y) -
            ZornVectorMatrix.mul (ZornVectorMatrix.conj u) (ZornVectorMatrix.mul v y))) z = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, map_sub, LinearMap.sub_apply, hS1 u v, hS1 v u]
    have hAc : trialityTrilinear x y ((bivectorSpinorC u v).1 z) =
        (1 / 2 : ℝ) * (zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y)
            (ZornVectorMatrix.mul z u)) v -
          zornBilin44 (ZornVectorMatrix.mul (ZornVectorMatrix.mul x y)
            (ZornVectorMatrix.mul z v)) u) := by
      change trialityTrilinear x y ((1 / 2 : ℝ) •
          (ZornVectorMatrix.mul (ZornVectorMatrix.mul z u) (ZornVectorMatrix.conj v) -
            ZornVectorMatrix.mul (ZornVectorMatrix.mul z v) (ZornVectorMatrix.conj u))) = _
      rw [map_smul, smul_eq_mul, map_sub, hC1 u v, hC1 v u]
    have hlinL (a b c : VZ) : zornBilin44 (a + b) c = zornBilin44 a c + zornBilin44 b c := by
      unfold zornBilin44
      rw [zvm_add_mul, zvm_trace_add]
    have hm1 := middle_moufang_polar u x y z
    have hm2 := middle_moufang_polar v x y z
    have hsc := zorn_moufang_bilin_identity u v (ZornVectorMatrix.mul y z) x
    rw [← hm1, ← hm2, hlinL, hlinL] at hsc
    rw [hAv, hAs, hAc]
    linarith [hsc]

/-- Projection from `SO44TrialityTriple` onto its vector component in `so44ZornLie`. -/
def trialityProj1 : SO44TrialityTriple →ₗ⁅ℝ⁆ so44ZornLie where
  toFun T := T.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private lemma trialityProj1_injective : Function.Injective trialityProj1 := by
  rw [← LieHom.ker_eq_bot]
  rw [eq_bot_iff]
  intro T hT
  have hAv : T.1.1 = 0 := hT
  have hleib : ∀ x y : VZ,
      ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj (ZornVectorMatrix.mul x y))) =
        ZornVectorMatrix.mul x (T.1.2.1.1 y) := by
    intro x y
    have h := triality_leibniz_apply T x y
    have h0 : T.1.1.1 x = 0 := congrArg (fun f : so44ZornLie => f.1 x) hAv
    have hzm : ∀ a : VZ, ZornVectorMatrix.mul 0 a = 0 := fun a => ZornVectorMatrix.zero_mul a
    rw [h0, hzm, zero_add] at h
    exact h
  let w : VZ := T.1.2.1.1 ZornVectorMatrix.one
  have hAs_eq : ∀ y : VZ, T.1.2.1.1 y =
      ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj y)) := by
    intro y
    have h := hleib ZornVectorMatrix.one y
    rw [ZornVectorMatrix.one_mul, ZornVectorMatrix.one_mul] at h
    exact h.symm
  have hAssoc : ∀ x y : VZ,
      ZornVectorMatrix.mul (ZornVectorMatrix.mul x y) w =
        ZornVectorMatrix.mul x (ZornVectorMatrix.mul y w) := by
    intro x y
    have h1 := hleib x y
    have h2 := hleib (ZornVectorMatrix.mul x y) ZornVectorMatrix.one
    rw [ZornVectorMatrix.mul_one] at h2
    have h3 := hleib y ZornVectorMatrix.one
    rw [ZornVectorMatrix.mul_one] at h3
    rw [← hAs_eq (ZornVectorMatrix.mul x y)] at h1 h2
    rw [← hAs_eq y] at h3
    rw [← h2, h1, h3]
  have hw_scalar : w.a = w.b ∧ w.v = 0 ∧ w.w = 0 := by
    have h01 := hAssoc (ZornVectorMatrix.U 0) (ZornVectorMatrix.U 1)
    have h12 := hAssoc (ZornVectorMatrix.U 1) (ZornVectorMatrix.U 2)
    have hv01 := hAssoc (ZornVectorMatrix.V 0) (ZornVectorMatrix.V 1)
    have ha01 := congrArg ZornVectorMatrix.a h01
    have hv01_0 := congrArg (fun z : VZ => z.v 0) h01
    have hv01_1 := congrArg (fun z : VZ => z.v 1) h01
    have hw01_2 := congrArg (fun z : VZ => z.w 2) h01
    have ha12 := congrArg ZornVectorMatrix.a h12
    have hv12_1 := congrArg (fun z : VZ => z.v 1) h12
    have hwv01_0 := congrArg (fun z : VZ => z.w 0) hv01
    simp [ZornVectorMatrix.U, ZornVectorMatrix.V, ZornVec3.basis, ZornVectorMatrix.mul, ZornVec3.dot, ZornVec3.cross, Fin.sum_univ_three, Fin.isValue] at ha01 hv01_0 hv01_1 hw01_2 ha12 hv12_1 hwv01_0
    have hv0 : w.v 0 = 0 := by linarith
    have hv1 : w.v 1 = 0 := by linarith
    have hv2 : w.v 2 = 0 := by linarith
    have hw0 : w.w 0 = 0 := by linarith
    have hw1 : w.w 1 = 0 := by linarith
    have hw2 : w.w 2 = 0 := by linarith
    refine ⟨by linarith, ?_, ?_⟩
    · funext i; fin_cases i <;> assumption
    · funext i; fin_cases i <;> assumption
  have hw_skew := T.1.2.1.2 ZornVectorMatrix.one ZornVectorMatrix.one
  have hw_eq : w = w.a • ZornVectorMatrix.one := by
    ext i
    · simp [ZornVectorMatrix.one]
    · simp [ZornVectorMatrix.one, hw_scalar.2.1]
    · simp [ZornVectorMatrix.one, hw_scalar.2.2]
    · simp [ZornVectorMatrix.one, hw_scalar.1]
  have hwa : w.a = 0 := by
    change zornBilin44 w ZornVectorMatrix.one + zornBilin44 ZornVectorMatrix.one w = 0 at hw_skew
    rw [zornBilin44_symm ZornVectorMatrix.one w, hw_eq] at hw_skew
    simp [zornBilin44, ZornVectorMatrix.one, ZornVectorMatrix.mul, ZornVectorMatrix.conj,
      ZornVectorMatrix.trace, ZornVec3.dot] at hw_skew
    linarith
  have hw0 : w = 0 := by rw [hw_eq, hwa, zero_smul]
  have hAs0 : T.1.2.1 = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := hleib x ZornVectorMatrix.one
    rw [ZornVectorMatrix.mul_one] at h
    change ZornVectorMatrix.conj (T.1.2.2.1 (ZornVectorMatrix.conj x)) =
      ZornVectorMatrix.mul x w at h
    have hmz : ∀ a : VZ, ZornVectorMatrix.mul a 0 = 0 := fun a => ZornVectorMatrix.mul_zero a
    rw [← hAs_eq x, hw0, hmz] at h
    exact h
  have hAc0 : T.1.2.2 = 0 := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have h := hAs_eq (ZornVectorMatrix.conj x)
    have h0 : T.1.2.1.1 (ZornVectorMatrix.conj x) = 0 := congrArg (fun f : so44ZornLie => f.1 _) hAs0
    have hcz : ZornVectorMatrix.conj (0 : VZ) = 0 := ZornVectorMatrix.conj_zero
    rw [h0, ZornVectorMatrix.conj_conj] at h
    have hc := congrArg ZornVectorMatrix.conj h
    rw [ZornVectorMatrix.conj_conj, hcz] at hc
    exact hc.symm
  apply Subtype.ext
  apply Prod.ext
  · exact hAv
  · apply Prod.ext
    · exact hAs0
    · exact hAc0

private def v44BasisVec : Fin 4 ⊕ Fin 4 → V44
  | Sum.inl i => (Pi.single i 1, 0)
  | Sum.inr j => (0, Pi.single j 1)

private lemma zornBilin44_v44BasisVec (k l : Fin 4 ⊕ Fin 4) :
    zornBilin44 (v44ToZorn (v44BasisVec k)) (v44ToZorn (v44BasisVec l)) =
      if k = l then 2 * sig44 k else 0 := by
  rw [zornBilin44_v44ToZorn, q44_polar_apply]
  rcases k with k | k <;> rcases l with l | l <;>
    fin_cases k <;> fin_cases l <;>
    simp [v44BasisVec, sig44, Fin.sum_univ_four]

private lemma v44_expand_zorn (x : VZ) :
    x = ∑ k : Fin 4 ⊕ Fin 4,
      (sig44 k / 2 * zornBilin44 (v44ToZorn (v44BasisVec k)) x) • v44ToZorn (v44BasisVec k) := by
  obtain ⟨u, rfl⟩ := v44ToZorn.surjective x
  apply v44ToZorn.symm.injective
  rw [map_sum]
  simp only [map_smul, LinearEquiv.symm_apply_apply]
  apply Prod.ext
  · funext i
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
      rfl | rfl | rfl | rfl <;>
    simp [zornBilin44_v44ToZorn, q44_polar_apply, v44BasisVec, sig44,
      Fintype.sum_sum_type, Fin.sum_univ_four]
  · funext i
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with
      rfl | rfl | rfl | rfl <;>
    · simp [zornBilin44_v44ToZorn, q44_polar_apply, v44BasisVec, sig44,
        Fintype.sum_sum_type, Fin.sum_univ_four]
      ring

private lemma trialityProj1_surjective : Function.Surjective trialityProj1 := by
  intro A
  let c : (Fin 4 ⊕ Fin 4) → (Fin 4 ⊕ Fin 4) → ℝ := fun k l =>
    (1 / 8 : ℝ) * (sig44 k * sig44 l) *
      zornBilin44 (A.1 (v44ToZorn (v44BasisVec k))) (v44ToZorn (v44BasisVec l))
  let T : SO44TrialityTriple :=
    ∑ k : Fin 4 ⊕ Fin 4, ∑ l : Fin 4 ⊕ Fin 4,
      c k l • bivectorTrialityLift (v44ToZorn (v44BasisVec k)) (v44ToZorn (v44BasisVec l))
  refine ⟨T, ?_⟩
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  obtain ⟨w, rfl⟩ := v44ToZorn.surjective x
  have hm : ∀ m : Fin 4 ⊕ Fin 4,
      (trialityProj1 T).1 (v44ToZorn (v44BasisVec m)) = A.1 (v44ToZorn (v44BasisVec m)) := by
    intro m
    dsimp [T]
    simp only [map_sum, map_smul]
    change (∑ k : Fin 4 ⊕ Fin 4, ∑ l : Fin 4 ⊕ Fin 4, c k l •
        (zornBilin44 (v44ToZorn (v44BasisVec k)) (v44ToZorn (v44BasisVec m)) •
          v44ToZorn (v44BasisVec l) -
         zornBilin44 (v44ToZorn (v44BasisVec l)) (v44ToZorn (v44BasisVec m)) •
          v44ToZorn (v44BasisVec k))) = A.1 (v44ToZorn (v44BasisVec m))
    simp_rw [zornBilin44_v44BasisVec, smul_sub, smul_smul, Finset.sum_sub_distrib]
    have hsum1 : (∑ k : Fin 4 ⊕ Fin 4, ∑ l : Fin 4 ⊕ Fin 4,
        (c k l * (if k = m then 2 * sig44 k else 0)) • v44ToZorn (v44BasisVec l)) =
        (1 / 2 : ℝ) • A.1 (v44ToZorn (v44BasisVec m)) := by
      have hinner : ∀ k : Fin 4 ⊕ Fin 4,
          (∑ l : Fin 4 ⊕ Fin 4,
            (c k l * (if k = m then 2 * sig44 k else 0)) • v44ToZorn (v44BasisVec l)) =
          if k = m then (1 / 2 : ℝ) • A.1 (v44ToZorn (v44BasisVec m)) else 0 := by
        intro k
        by_cases hkm : k = m
        · subst hkm
          simp only [↓reduceIte]
          conv_rhs => rw [v44_expand_zorn (A.1 (v44ToZorn (v44BasisVec k)))]
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_smul]
          congr 1
          dsimp [c]
          rw [zornBilin44_symm (v44ToZorn (v44BasisVec l))]
          have hs : sig44 k * sig44 k = 1 := sig44_mul_self k
          calc
            (1 / 8 : ℝ) * (sig44 k * sig44 l) *
                zornBilin44 (A.1 (v44ToZorn (v44BasisVec k))) (v44ToZorn (v44BasisVec l)) *
                (2 * sig44 k)
                = (1 / 4 : ℝ) * (sig44 k * sig44 k) * sig44 l *
                    zornBilin44 (A.1 (v44ToZorn (v44BasisVec k))) (v44ToZorn (v44BasisVec l)) := by
                  ring
            _ = (1 / 2 : ℝ) * (sig44 l / 2 *
                    zornBilin44 (A.1 (v44ToZorn (v44BasisVec k))) (v44ToZorn (v44BasisVec l))) := by
                  rw [hs]; ring
        · simp only [hkm, ↓reduceIte, MulZeroClass.mul_zero, zero_smul, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq']
      simp
    have hsum2 : (∑ k : Fin 4 ⊕ Fin 4, ∑ l : Fin 4 ⊕ Fin 4,
        (c k l * (if l = m then 2 * sig44 l else 0)) • v44ToZorn (v44BasisVec k)) =
        -((1 / 2 : ℝ) • A.1 (v44ToZorn (v44BasisVec m))) := by
      rw [Finset.sum_comm]
      have hinner : ∀ l : Fin 4 ⊕ Fin 4,
          (∑ k : Fin 4 ⊕ Fin 4,
            (c k l * (if l = m then 2 * sig44 l else 0)) • v44ToZorn (v44BasisVec k)) =
          if l = m then -((1 / 2 : ℝ) • A.1 (v44ToZorn (v44BasisVec m))) else 0 := by
        intro l
        by_cases hlm : l = m
        · subst hlm
          simp only [↓reduceIte]
          conv_rhs => rw [v44_expand_zorn (A.1 (v44ToZorn (v44BasisVec l)))]
          rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul, ← neg_smul]
          congr 1
          dsimp [c]
          have hskew := A.2 (v44ToZorn (v44BasisVec k)) (v44ToZorn (v44BasisVec l))
          have hskew' : zornBilin44 (A.1 (v44ToZorn (v44BasisVec k))) (v44ToZorn (v44BasisVec l)) =
              -zornBilin44 (v44ToZorn (v44BasisVec k)) (A.1 (v44ToZorn (v44BasisVec l))) := by
            linarith
          rw [hskew', zornBilin44_symm (v44ToZorn (v44BasisVec k))]
          have hs : sig44 l * sig44 l = 1 := sig44_mul_self l
          calc
            (1 / 8 : ℝ) * (sig44 k * sig44 l) *
                -zornBilin44 (A.1 (v44ToZorn (v44BasisVec l))) (v44ToZorn (v44BasisVec k)) *
                (2 * sig44 l)
                = -((1 / 4 : ℝ) * (sig44 l * sig44 l) * sig44 k *
                    zornBilin44 (A.1 (v44ToZorn (v44BasisVec l))) (v44ToZorn (v44BasisVec k))) := by
                  ring
            _ = -((1 / 2 : ℝ) * (sig44 k / 2 *
                    zornBilin44 (A.1 (v44ToZorn (v44BasisVec l))) (v44ToZorn (v44BasisVec k)))) := by
                  rw [hs]; ring
        · simp only [hlm, ↓reduceIte, MulZeroClass.mul_zero, zero_smul, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum1, hsum2, sub_neg_eq_add, ← add_smul]
    norm_num
  have hlin : ∀ z : VZ, (trialityProj1 T).1 z = A.1 z := by
    intro z
    conv_lhs => rw [v44_expand_zorn z]
    conv_rhs => rw [v44_expand_zorn z]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hm m]
  exact hlin (v44ToZorn w)

/-- Lie algebra isomorphism `SO44TrialityTriple ≃ₗ⁅ℝ⁆ so44ZornLie`. -/
def trialityTripleEquivSO44Zorn : SO44TrialityTriple ≃ₗ⁅ℝ⁆ so44ZornLie :=
  LieEquiv.ofBijective trialityProj1 ⟨trialityProj1_injective, trialityProj1_surjective⟩

/-- Lie algebra isomorphism `so44LeviSubalgebra ≃ₗ⁅ℝ⁆ SO44TrialityTriple`. -/
def so44LeviEquivTrialityTriple : so44LeviSubalgebra ≃ₗ⁅ℝ⁆ SO44TrialityTriple :=
  so44ZornEquivLevi.symm.trans trialityTripleEquivSO44Zorn.symm

/-- Transported `S₃` triality automorphism action directly on `so44LeviSubalgebra`. -/
def so44LeviTrialityAction (g : Equiv.Perm (Fin 3)) :
    so44LeviSubalgebra ≃ₗ⁅ℝ⁆ so44LeviSubalgebra :=
  (so44LeviEquivTrialityTriple.trans (trialityS3Action g)).trans
    so44LeviEquivTrialityTriple.symm

theorem so44_levi_triality_action_one (M : so44LeviSubalgebra) :
    so44LeviTrialityAction 1 M = M := by
  simp [so44LeviTrialityAction, triality_s3_action_one]

theorem so44_levi_triality_action_mul (g h : Equiv.Perm (Fin 3)) (M : so44LeviSubalgebra) :
    so44LeviTrialityAction (g * h) M =
      so44LeviTrialityAction g (so44LeviTrialityAction h M) := by
  simp [so44LeviTrialityAction, triality_s3_action_mul]

/-- Fixed-point Lie subalgebra of `S₃`-triality inside `so44LeviSubalgebra`. -/
def so44LeviTrialityFixedSubalgebra : LieSubalgebra ℝ so44LeviSubalgebra where
  carrier := {M | ∀ g : Equiv.Perm (Fin 3), so44LeviTrialityAction g M = M}
  zero_mem' g := map_zero (so44LeviTrialityAction g)
  add_mem' {M N} hM hN g := by rw [map_add, hM g, hN g]
  smul_mem' r {M} hM g := by rw [map_smul, hM g]
  lie_mem' {M N} hM hN g := by rw [LieEquiv.map_lie, hM g, hN g]

private lemma so44LeviEquivTrialityTriple_mem_fixed {M : so44LeviSubalgebra}
    (hM : M ∈ so44LeviTrialityFixedSubalgebra) :
    so44LeviEquivTrialityTriple M ∈ trialityFixedSubalgebra := fun g => by
  have h := congrArg so44LeviEquivTrialityTriple (hM g)
  dsimp [so44LeviTrialityAction] at h
  simpa only [LieEquiv.trans_apply, LieEquiv.apply_symm_apply] using h

private lemma so44LeviEquivTrialityTriple_symm_mem_fixed {T : SO44TrialityTriple}
    (hT : T ∈ trialityFixedSubalgebra) :
    so44LeviEquivTrialityTriple.symm T ∈ so44LeviTrialityFixedSubalgebra := fun g => by
  dsimp [so44LeviTrialityAction]
  simp only [LieEquiv.apply_symm_apply, hT g]

/-- Lie algebra isomorphism `so44LeviTrialityFixedSubalgebra ≃ₗ⁅ℝ⁆ trialityFixedSubalgebra`. -/
def so44LeviTrialityFixedEquivTrialityFixed :
    so44LeviTrialityFixedSubalgebra ≃ₗ⁅ℝ⁆ trialityFixedSubalgebra where
  toFun M := ⟨so44LeviEquivTrialityTriple M.1, so44LeviEquivTrialityTriple_mem_fixed M.2⟩
  invFun T := ⟨so44LeviEquivTrialityTriple.symm T.1,
    so44LeviEquivTrialityTriple_symm_mem_fixed T.2⟩
  left_inv M := Subtype.ext (so44LeviEquivTrialityTriple.symm_apply_apply M.1)
  right_inv T := Subtype.ext (so44LeviEquivTrialityTriple.apply_symm_apply T.1)
  map_add' M N := Subtype.ext (map_add so44LeviEquivTrialityTriple M.1 N.1)
  map_smul' r M := Subtype.ext (map_smul so44LeviEquivTrialityTriple r M.1)
  map_lie' {M N} := Subtype.ext (LieEquiv.map_lie so44LeviEquivTrialityTriple M.1 N.1)

/-- Lie algebra isomorphism `so44LeviTrialityFixedSubalgebra ≃ₗ⁅ℝ⁆ G2Der` (`dim = 14`). -/
def so44LeviTrialityFixedEquivG2 :
    so44LeviTrialityFixedSubalgebra ≃ₗ⁅ℝ⁆ G2Der :=
  so44LeviTrialityFixedEquivTrialityFixed.trans trialityFixedEquivG2

theorem finrank_so44_levi_triality_fixed_subalgebra :
    Module.finrank ℝ ↥so44LeviTrialityFixedSubalgebra = 14 := by
  rw [so44LeviTrialityFixedEquivG2.toLinearEquiv.finrank_eq]
  exact real_split_g2_derivation_finrank

theorem so44_levi_triality_not_trivial :
    ∃ M : so44LeviSubalgebra,
      so44LeviTrialityAction tauPerm M ≠ M ∧
      so44LeviTrialityAction sigmaPerm M ≠ M ∧
      M ∉ so44LeviTrialityFixedSubalgebra := by
  refine ⟨so44LeviEquivTrialityTriple.symm trialityOuterWitness, ?_, ?_, ?_⟩
  · intro h
    have h' := congrArg so44LeviEquivTrialityTriple h
    simp [so44LeviTrialityAction, triality_s3_action_tau] at h'
    exact triality_outer_not_fixed_witness.1 h'
  · intro h
    have h' := congrArg so44LeviEquivTrialityTriple h
    simp [so44LeviTrialityAction, triality_s3_action_sigma] at h'
    exact triality_outer_not_fixed_witness.2.1 h'
  · intro hmem
    have h := congrArg so44LeviEquivTrialityTriple (hmem tauPerm)
    simp [so44LeviTrialityAction, triality_s3_action_tau] at h
    exact triality_outer_not_fixed_witness.1 h

end SO44LeviTrialityLift

section Flag5OrthogonalAndConformalChain

/-- Injective Lie embedding `so43Subalgebra →ₗ⁅ℝ⁆ so44LeviSubalgebra`. -/
def so43ToSO44 : so43Subalgebra →ₗ⁅ℝ⁆ so44LeviSubalgebra :=
  LieSubalgebra.inclusion so43Subalgebra_le_so44

/-- Injective Lie embedding `G2Der →ₗ⁅ℝ⁆ so44LeviSubalgebra`. -/
def g2SplitInSO44 : G2Der →ₗ⁅ℝ⁆ so44LeviSubalgebra :=
  so43ToSO44.comp g2SplitInSO43

/-- Injective Lie embedding `so44LeviSubalgebra →ₗ⁅ℝ⁆ so55KreinLieSubalgebra`. -/
def so44ToSO55Krein : so44LeviSubalgebra →ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  LieSubalgebra.inclusion so44LeviSubalgebra_le_so55

/-- Injective Lie embedding `so24Subalgebra →ₗ⁅ℝ⁆ so55KreinLieSubalgebra`. -/
def so24ToSO55Krein : so24Subalgebra →ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  LieSubalgebra.inclusion so24Subalgebra_le_so55

theorem g2_split_in_so44_injective : Function.Injective g2SplitInSO44 :=
  (LieSubalgebra.inclusion_injective so43Subalgebra_le_so44).comp g2SplitInSO43_injective

theorem so44_to_so55_krein_comp_g2_split_in_so44 :
    so44ToSO55Krein.comp g2SplitInSO44 = g2SplitInSO55 := by
  ext D i j
  rfl

theorem orthogonal_chain_injections_and_finranks :
    Function.Injective g2SplitInSO43 ∧
    Function.Injective so43ToSO44 ∧
    Function.Injective g2SplitInSO44 ∧
    Function.Injective so44ToSO55Krein ∧
    Function.Injective g2SplitInSO55 ∧
    Module.finrank ℝ G2Der = 14 ∧
    Module.finrank ℝ ↥so43Subalgebra = 21 ∧
    Module.finrank ℝ ↥so44LeviSubalgebra = 28 ∧
    Module.finrank ℝ ↥so55KreinLieSubalgebra = 45 ∧
    (14 < 21 ∧ 21 < 28 ∧ 28 < 45) :=
  ⟨g2SplitInSO43_injective,
   LieSubalgebra.inclusion_injective so43Subalgebra_le_so44,
   g2_split_in_so44_injective,
   LieSubalgebra.inclusion_injective so44LeviSubalgebra_le_so55,
   g2SplitInSO55_injective,
   real_split_g2_derivation_finrank,
   so43Subalgebra_finrank,
   so44LeviSubalgebra_finrank,
   so55KreinLieSubalgebra_finrank,
   by omega⟩

theorem g2_split_in_so44_mem_triality_fixed (D : G2Der) :
    so44ZornEquivLevi (vderToSO44Zorn (vectorCanonicalLieEquiv.symm D)) = g2SplitInSO44 D := by
  apply Subtype.ext
  ext i j
  simp only [so44ZornEquivLevi, g2SplitInSO44, so43ToSO44, g2SplitInSO43,
    LieSubalgebra.coe_inclusion, LieEquiv.coe_mk, LieHom.coe_mk, LieHom.comp_apply,
    mat10OfV44End, mat10OfR34End, LinearMap.toMatrixAlgEquiv_apply, LinearMap.comp_apply,
    Pi.basisFun_repr, Pi.basisFun_apply]
  let D_v : VDer := vectorCanonicalLieEquiv.symm D
  have hD_apply : ∀ X : CZ, D.1 X = canonicalVectorEquiv.symm (D_v (canonicalVectorEquiv X)) := by
    intro X
    have hv := congrArg (fun f : canonicalZornDerivations => f.1 X)
      (vectorCanonicalLieEquiv.apply_symm_apply D)
    simp [D_v, vectorCanonicalLieEquiv, vectorCanonicalLinearEquiv,
      vectorToCanonicalDerivation, vectorToCanonicalEnd_apply] at hv ⊢
  have hcompat_r34 : ∀ u : R34,
      v44ToZorn (![0, u.1 0, u.1 1, u.1 2], u.2) = canonicalVectorEquiv (r34ToImZorn u).1 := by
    intro u
    have hcoe : (r34ToImZorn u).1 =
        { a := u.2 0
          b := -(u.2 0)
          x := fun k => u.1 k - u.2 ⟨k.val + 1, by omega⟩
          y := fun k => -(u.1 k + u.2 ⟨k.val + 1, by omega⟩) } :=
      InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val _
    rw [hcoe]
    ext k
    · simp [v44ToZorn, canonicalVectorEquiv]
    · fin_cases k <;> simp [v44ToZorn, canonicalVectorEquiv]
    · fin_cases k <;> simp [v44ToZorn, canonicalVectorEquiv]
    · simp [v44ToZorn, canonicalVectorEquiv]
  have hD_im : ∀ X : ImO,
      v44ToZorn.symm (canonicalVectorEquiv ((realSplitG2EquivStabilizer D).1 X).1) =
        (![0, (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1 X)).1 0,
          (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1 X)).1 1,
          (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1 X)).1 2],
         (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1 X)).2) := by
    intro X
    apply v44ToZorn.injective
    rw [v44ToZorn.apply_symm_apply, hcompat_r34, r34ToImZorn.apply_symm_apply]
  have hfin_r34 : ∀ u : R34,
      v44ToFin10Aligned (![0, u.1 0, u.1 1, u.1 2], u.2) i = r34ToFin10 u i := by
    intro u
    fin_cases i <;> simp [v44ToFin10Aligned, r34ToFin10]
  have hsingle : ∀ j' : Fin 10, j' ≠ 4 →
      fin10ToV44Aligned (Pi.single j' (1 : ℝ)) =
        (![0, (fin10ToR34 (Pi.single j' (1 : ℝ))).1 0,
          (fin10ToR34 (Pi.single j' (1 : ℝ))).1 1,
          (fin10ToR34 (Pi.single j' (1 : ℝ))).1 2],
         (fin10ToR34 (Pi.single j' (1 : ℝ))).2) := by
    intro j' hj4
    fin_cases j'
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · exact False.elim (hj4 rfl)
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
    · simp [fin10ToV44Aligned, fin10ToR34]
  by_cases hj4 : j = 4
  · subst hj4
    have h4v : fin10ToV44Aligned (Pi.single (4 : Fin 10) (1 : ℝ)) = (![1, 0, 0, 0], 0) := by
      apply Prod.ext <;> funext k <;> fin_cases k <;> simp [fin10ToV44Aligned]
    have h4z : v44ToZorn (![1, 0, 0, 0], 0) = ZornVectorMatrix.one := by
      ext k
      · simp [v44ToZorn, ZornVectorMatrix.one]
      · fin_cases k <;> simp [v44ToZorn, ZornVectorMatrix.one]
      · fin_cases k <;> simp [v44ToZorn, ZornVectorMatrix.one]
      · simp [v44ToZorn, ZornVectorMatrix.one]
    have h4r : fin10ToR34 (Pi.single (4 : Fin 10) (1 : ℝ)) = 0 := by
      apply Prod.ext <;> funext k <;> fin_cases k <;> simp [fin10ToR34]
    change v44ToFin10Aligned (v44ToZorn.symm (D_v (v44ToZorn (fin10ToV44Aligned (Pi.single 4 1))))) i =
      r34ToFin10 (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1
        (r34ToImZorn (fin10ToR34 (Pi.single 4 1))))) i
    rw [h4v, h4z, vder_map_one D_v, map_zero, map_zero, h4r, map_zero, map_zero, map_zero,
      map_zero]
  · change v44ToFin10Aligned (v44ToZorn.symm (D_v (v44ToZorn (fin10ToV44Aligned (Pi.single j 1))))) i =
      r34ToFin10 (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1
        (r34ToImZorn (fin10ToR34 (Pi.single j 1))))) i
    rw [hsingle j hj4, hcompat_r34]
    have hdz : D_v (canonicalVectorEquiv (r34ToImZorn (fin10ToR34 (Pi.single j 1))).1) =
        canonicalVectorEquiv ((realSplitG2EquivStabilizer D).1
          (r34ToImZorn (fin10ToR34 (Pi.single j 1)))).1 := by
      have h := hD_apply (r34ToImZorn (fin10ToR34 (Pi.single j 1))).1
      have h' := congrArg canonicalVectorEquiv h
      rw [canonicalVectorEquiv.apply_symm_apply] at h'
      exact h'.symm
    rw [hdz, hD_im, hfin_r34]

theorem g2_split_in_so44_mem_so44_levi_triality_fixed (D : G2Der) :
    g2SplitInSO44 D ∈ so44LeviTrialityFixedSubalgebra := by
  rw [← g2_split_in_so44_mem_triality_fixed D]
  intro g
  dsimp [so44LeviTrialityAction, so44LeviEquivTrialityTriple]
  simp only [LieEquiv.symm_apply_apply]
  have hfix : vderToTrialityTriple (vectorCanonicalLieEquiv.symm D) ∈ trialityFixedSubalgebra :=
    vderToTrialityTriple_mem_fixed (vectorCanonicalLieEquiv.symm D)
  have htr : trialityTripleEquivSO44Zorn.symm (vderToSO44Zorn (vectorCanonicalLieEquiv.symm D)) =
      vderToTrialityTriple (vectorCanonicalLieEquiv.symm D) := by
    apply trialityTripleEquivSO44Zorn.injective
    change trialityTripleEquivSO44Zorn (trialityTripleEquivSO44Zorn.symm
      (vderToSO44Zorn (vectorCanonicalLieEquiv.symm D))) = _
    rw [trialityTripleEquivSO44Zorn.apply_symm_apply]
    rfl
  rw [htr, hfix g]
  rfl

/-- Standard `(2,4)` metric on `Fin 2 ⊕ Fin 4`. -/
def eta24Mat : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Standard `(4,2)` metric on `Fin 4 ⊕ Fin 2`. -/
def eta42Mat : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 1 0 0 (-1)

/-- Abstract `so(2,4)` Lie subalgebra on `Fin 2 ⊕ Fin 4`. -/
def so24AbstractLie : LieSubalgebra ℝ (Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) :=
  skewAdjointMatricesLieSubalgebra eta24Mat

/-- Abstract `so(4,2)` Lie subalgebra on `Fin 4 ⊕ Fin 2`. -/
def so42AbstractLie : LieSubalgebra ℝ (Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ) :=
  skewAdjointMatricesLieSubalgebra eta42Mat

private lemma reindex_sumComm_eta24 :
    Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)) (Equiv.sumComm (Fin 2) (Fin 4)) eta24Mat =
      -eta42Mat := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;>
    simp [Matrix.reindex_apply, eta24Mat, eta42Mat, Matrix.fromBlocks, Matrix.one_apply]

/-- Explicit Lie algebra isomorphism `so(2,4) ≃ₗ⁅ℝ⁆ so(4,2)`. -/
def so24EquivSo42 : so24AbstractLie ≃ₗ⁅ℝ⁆ so42AbstractLie where
  toFun A := ⟨Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)) (Equiv.sumComm (Fin 2) (Fin 4))
      (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ), by
    change Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)) (Equiv.sumComm (Fin 2) (Fin 4))
        (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) ∈
      skewAdjointMatricesLieSubalgebra eta42Mat
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hA : (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ)ᵀ * eta24Mat +
        eta24Mat * (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) = 0 :=
      (mem_skewAdjoint_iff_add_eq_zero _ _).mp A.2
    have he := congrArg
      (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4))) hA
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4))
          (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ)ᵀ =
        (Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)) (Equiv.sumComm (Fin 2) (Fin 4))
          (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ))ᵀ := by
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hE : Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)) eta24Mat =
        -eta42Mat := reindex_sumComm_eta24
    rw [hT, hE, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero] at he
    exact he⟩
  invFun B := ⟨Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)).symm
      (Equiv.sumComm (Fin 2) (Fin 4)).symm
      (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ), by
    change Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)).symm
        (Equiv.sumComm (Fin 2) (Fin 4)).symm
        (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ) ∈
      skewAdjointMatricesLieSubalgebra eta24Mat
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hB : (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ)ᵀ * eta42Mat +
        eta42Mat * (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ) = 0 :=
      (mem_skewAdjoint_iff_add_eq_zero _ _).mp B.2
    have he := congrArg
      (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)).symm) hB
    simp only [map_add, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)).symm
          (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ)ᵀ =
        (Matrix.reindex (Equiv.sumComm (Fin 2) (Fin 4)).symm
          (Equiv.sumComm (Fin 2) (Fin 4)).symm
          (B : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) ℝ))ᵀ := by
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hE : Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)).symm eta42Mat =
        -eta24Mat := by
      rw [← neg_neg (Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)).symm eta42Mat),
        ← map_neg, ← reindex_sumComm_eta24]
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    rw [hT, hE, Matrix.mul_neg, Matrix.neg_mul, ← neg_add, neg_eq_zero] at he
    exact he⟩
  left_inv A := by apply Subtype.ext; ext p q; simp [Matrix.reindex_apply]
  right_inv B := by apply Subtype.ext; ext p q; simp [Matrix.reindex_apply]
  map_add' _ _ := by apply Subtype.ext; ext p q; simp [Matrix.reindex_apply]
  map_smul' _ _ := by apply Subtype.ext; ext p q; simp [Matrix.reindex_apply]
  map_lie' {A B} := by
    apply Subtype.ext
    change Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4))
        ((A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) * B - B * A) =
      Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)) A *
          Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)) B -
        Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)) B *
          Matrix.reindexAlgEquiv ℝ ℝ (Equiv.sumComm (Fin 2) (Fin 4)) A
    simp only [map_sub, map_mul]

private def conf24Split : (Fin 2 ⊕ Fin 4) ⊕ Fin 4 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inl 1) => 1
    | Sum.inl (Sum.inr 0) => 5
    | Sum.inl (Sum.inr 1) => 7
    | Sum.inl (Sum.inr 2) => 8
    | Sum.inl (Sum.inr 3) => 9
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
    | Sum.inr 2 => 4
    | Sum.inr 3 => 6
  invFun k := match k with
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inl 1)
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
    | 4 => Sum.inr 2
    | 5 => Sum.inl (Sum.inr 0)
    | 6 => Sum.inr 3
    | 7 => Sum.inl (Sum.inr 1)
    | 8 => Sum.inl (Sum.inr 2)
    | 9 => Sum.inl (Sum.inr 3)
  left_inv s := by
    rcases s with (a | a) | b
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · fin_cases b <;> rfl
  right_inv k := by fin_cases k <;> rfl

private def embed24Mat (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  Matrix.reindex conf24Split conf24Split (Matrix.fromBlocks A 0 0 0)

private lemma embed24Mat_mul (A B : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) :
    embed24Mat (A * B) = embed24Mat A * embed24Mat B := by
  dsimp [embed24Mat]
  change Matrix.reindexAlgEquiv ℝ ℝ conf24Split (Matrix.fromBlocks (A * B) 0 0 0) =
    Matrix.reindexAlgEquiv ℝ ℝ conf24Split (Matrix.fromBlocks A 0 0 0) *
      Matrix.reindexAlgEquiv ℝ ℝ conf24Split (Matrix.fromBlocks B 0 0 0)
  rw [← map_mul, Matrix.fromBlocks_multiply]
  simp

private lemma embed24Mat_mem_so24 {A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ}
    (hA : A ∈ so24AbstractLie) : embed24Mat A ∈ so24Subalgebra := by
  have hSkew : Aᵀ * eta24Mat + eta24Mat * A = 0 :=
    (mem_skewAdjoint_iff_add_eq_zero _ _).mp hA
  refine ⟨?_, ?_⟩
  · rw [isSO55KreinMatrix_iff_entry]
    intro i j
    rcases hi : conf24Split.symm i with a | a <;> rcases hj : conf24Split.symm j with b | b
    · have hi' : i = conf24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      have hEntry := congrFun (congrFun hSkew a) b
      dsimp [embed24Mat, Matrix.reindex_apply, Matrix.fromBlocks]
      simp only [Equiv.symm_apply_apply]
      rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
        simp [Matrix.mul_apply, eta24Mat, Matrix.fromBlocks, Matrix.one_apply,
          sign55, conf24Split] at hEntry ⊢ <;>
        linear_combination hEntry
    · have hi' : i = conf24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed24Mat, Matrix.reindex_apply, Matrix.fromBlocks]
    · have hi' : i = conf24Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed24Mat, Matrix.reindex_apply, Matrix.fromBlocks]
    · have hi' : i = conf24Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [embed24Mat, Matrix.reindex_apply, Matrix.fromBlocks]
  · intro i j hij
    dsimp [embed24Mat, Matrix.reindex_apply]
    rcases hi : conf24Split.symm i with a | a <;> rcases hj : conf24Split.symm j with b | b
    · have hi' : i = conf24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      exfalso
      rcases hij with h1 | h2
      · rcases a with a | a <;> fin_cases a <;> exact h1 (by simp [conf24Split, S24])
      · rcases b with b | b <;> fin_cases b <;> exact h2 (by simp [conf24Split, S24])
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]
    · simp [Matrix.fromBlocks]

/-- Explicit Lie algebra isomorphism `so24AbstractLie ≃ₗ⁅ℝ⁆ so24Subalgebra`. -/
def so24EquivSo24Subalgebra : so24AbstractLie ≃ₗ⁅ℝ⁆ so24Subalgebra where
  toFun A := ⟨embed24Mat (A : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ),
    embed24Mat_mem_so24 A.2⟩
  invFun B := ⟨Matrix.of (fun a b =>
      (B : Matrix (Fin 10) (Fin 10) ℝ) (conf24Split (Sum.inl a)) (conf24Split (Sum.inl b))), by
    change Matrix.of (fun a b =>
      (B : Matrix (Fin 10) (Fin 10) ℝ) (conf24Split (Sum.inl a)) (conf24Split (Sum.inl b))) ∈
      skewAdjointMatricesLieSubalgebra eta24Mat
    rw [mem_skewAdjoint_iff_add_eq_zero]
    have hB := (isSO55KreinMatrix_iff_entry _).mp B.2.1
    ext a b
    have hEntry := hB (conf24Split (Sum.inl a)) (conf24Split (Sum.inl b))
    rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, eta24Mat, Matrix.fromBlocks, Matrix.one_apply,
        sign55, conf24Split] at hEntry ⊢ <;>
      linear_combination hEntry⟩
  left_inv A := by
    apply Subtype.ext
    ext a b
    simp [embed24Mat, Matrix.reindex_apply, Matrix.fromBlocks]
  right_inv B := by
    apply Subtype.ext
    ext i j
    dsimp [embed24Mat, Matrix.reindex_apply]
    rcases hi : conf24Split.symm i with a | a <;> rcases hj : conf24Split.symm j with b | b
    · have hi' : i = conf24Split (Sum.inl a) := (Equiv.symm_apply_eq _).mp hi
      have hj' : j = conf24Split (Sum.inl b) := (Equiv.symm_apply_eq _).mp hj
      subst hi' hj'
      simp [Matrix.fromBlocks]
    · have hj' : j = conf24Split (Sum.inr b) := (Equiv.symm_apply_eq _).mp hj
      subst hj'
      have hnot : conf24Split (Sum.inr b) ∉ S24 := by fin_cases b <;> simp [conf24Split, S24]
      exact (B.2.2 i _ (Or.inr hnot)).symm
    · have hi' : i = conf24Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : conf24Split (Sum.inr a) ∉ S24 := by fin_cases a <;> simp [conf24Split, S24]
      exact (B.2.2 _ j (Or.inl hnot)).symm
    · have hi' : i = conf24Split (Sum.inr a) := (Equiv.symm_apply_eq _).mp hi
      subst hi'
      have hnot : conf24Split (Sum.inr a) ∉ S24 := by fin_cases a <;> simp [conf24Split, S24]
      exact (B.2.2 _ j (Or.inl hnot)).symm
  map_add' A₁ A₂ := by
    apply Subtype.ext
    ext i j
    dsimp [embed24Mat, Matrix.reindex_apply]
    rcases conf24Split.symm i with a | a <;> rcases conf24Split.symm j with b | b <;>
      simp [Matrix.fromBlocks]
  map_smul' c A := by
    apply Subtype.ext
    ext i j
    dsimp [embed24Mat, Matrix.reindex_apply]
    rcases conf24Split.symm i with a | a <;> rcases conf24Split.symm j with b | b <;>
      simp [Matrix.fromBlocks]
  map_lie' {A₁ A₂} := by
    apply Subtype.ext
    change embed24Mat ((A₁ : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ) * A₂ - A₂ * A₁) =
      embed24Mat A₁ * embed24Mat A₂ - embed24Mat A₂ * embed24Mat A₁
    have hsub : ∀ X Y : Matrix (Fin 2 ⊕ Fin 4) (Fin 2 ⊕ Fin 4) ℝ,
        embed24Mat (X - Y) = embed24Mat X - embed24Mat Y := by
      intro X Y
      ext i j
      dsimp [embed24Mat, Matrix.reindex_apply]
      rcases conf24Split.symm i with a | a <;> rcases conf24Split.symm j with b | b <;>
        simp [Matrix.fromBlocks]
    rw [hsub, embed24Mat_mul, embed24Mat_mul]

/-- Explicit Lie algebra isomorphism `so42AbstractLie ≃ₗ⁅ℝ⁆ so24Subalgebra`. -/
def so42EquivSo24Subalgebra : so42AbstractLie ≃ₗ⁅ℝ⁆ so24Subalgebra :=
  so24EquivSo42.symm.trans so24EquivSo24Subalgebra

theorem so42_embedding_finrank :
    Function.Injective (so24ToSO55Krein.comp so42EquivSo24Subalgebra.toLieHom) ∧
    Module.finrank ℝ ↥so42AbstractLie = 15 ∧
    Module.finrank ℝ ↥so24Subalgebra = 15 ∧
    15 < 45 :=
  ⟨(LieSubalgebra.inclusion_injective so24Subalgebra_le_so55).comp
      so42EquivSo24Subalgebra.injective,
   by rw [so42EquivSo24Subalgebra.toLinearEquiv.finrank_eq, so24_finrank],
   so24_finrank,
   by omega⟩

private lemma cz_generated_from_236 (D : G2Der)
    (hz2 : D.1 { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] } = 0)
    (hz3 : D.1 { a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] } = 0)
    (hz6 : D.1 { a := 1, b := -1, x := 0, y := 0 } = 0) :
    D = 0 := by
  let z1 : CZ := { a := 0, b := 0, x := ![1, 0, 0], y := ![-1, 0, 0] }
  let z2 : CZ := { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] }
  let z3 : CZ := { a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] }
  let z6 : CZ := { a := 1, b := -1, x := 0, y := 0 }
  have hz22 : z2 * z2 = -(1 : CZ) := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z2, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [z2, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [z2, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [z2, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
  have hz23 : z2 * z3 = -z1 := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z1, z2, z3, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [z1, z2, z3, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [z1, z2, z3, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [z1, z2, z3, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
  have hD1 : D.1 (1 : CZ) = 0 := by
    have h := D.2 z2 z2
    rw [hz2, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, add_zero, hz22, map_neg] at h
    exact neg_eq_zero.mp h
  have hDz1 : D.1 z1 = 0 := by
    have h := D.2 z2 z3
    rw [hz2, hz3, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, add_zero, hz23, map_neg] at h
    exact neg_eq_zero.mp h
  have hDz16 : D.1 (z1 * z6) = 0 := by
    rw [D.2 z1 z6, hDz1, hz6, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, add_zero]
  have hDz26 : D.1 (z2 * z6) = 0 := by
    rw [D.2 z2 z6, hz2, hz6, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, add_zero]
  have hDz36 : D.1 (z3 * z6) = 0 := by
    rw [D.2 z3 z6, hz3, hz6, InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.zero_mul,
      InfoGeometry.Algebra.Zorn.CanonicalVectorMatrixBridge.mul_zero, add_zero]
  have hz16 : z1 * z6 = { a := 0, b := 0, x := ![-1, 0, 0], y := ![-1, 0, 0] } := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z1, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [z1, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [z1, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [z1, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
  have hz26 : z2 * z6 = { a := 0, b := 0, x := ![0, -1, 0], y := ![0, -1, 0] } := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z2, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [z2, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [z2, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [z2, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
  have hz36 : z3 * z6 = { a := 0, b := 0, x := ![0, 0, -1], y := ![0, 0, -1] } := by
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z3, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · simp [z3, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.dot]
    · funext i; fin_cases i <;>
        simp [z3, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
    · funext i; fin_cases i <;>
        simp [z3, z6, InfoGeometry.Canonical.ZornMatrix.mul, InfoGeometry.Canonical.ZornMatrix.cross]
  apply Subtype.ext
  apply LinearMap.ext
  intro X
  have hspan : X =
      ((X.a + X.b) / 2) • (1 : CZ) + ((X.a - X.b) / 2) • z6 +
      ((X.x 0 - X.y 0) / 2) • z1 + ((X.x 1 - X.y 1) / 2) • z2 +
      ((X.x 2 - X.y 2) / 2) • z3 +
      (-(X.x 0 + X.y 0) / 2) • (z1 * z6) + (-(X.x 1 + X.y 1) / 2) • (z2 * z6) +
      (-(X.x 2 + X.y 2) / 2) • (z3 * z6) := by
    rw [hz16, hz26, hz36]
    apply InfoGeometry.Canonical.ZornMatrix.ext
    · simp [z1, z2, z3, z6]; ring
    · simp [z1, z2, z3, z6]; ring
    · funext i; fin_cases i <;> simp [z1, z2, z3, z6] <;> ring
    · funext i; fin_cases i <;> simp [z1, z2, z3, z6] <;> ring
  have hz2' : D.1 z2 = 0 := hz2
  have hz3' : D.1 z3 = 0 := hz3
  have hz6' : D.1 z6 = 0 := hz6
  rw [hspan]
  simp only [map_add, map_smul, hD1, hDz1, hz2', hz3', hz6', hDz16, hDz26, hDz36, smul_zero, add_zero]
  simp

/-- Flag 5 ambient disjointness: `g_{2(2)} ∩ so(2,4) = ⊥` inside `Matrix (Fin 10) (Fin 10) ℝ`. -/
theorem g2_inf_so24_eq_bot :
    ((so55KreinLieSubalgebra.incl).comp g2SplitInSO55).range ⊓ so24Subalgebra = ⊥ := by
  rw [eq_bot_iff]
  rintro M ⟨⟨D, rfl⟩, hM24⟩
  have hcol : ∀ j : Fin 10, j ∉ S24 → ∀ i : Fin 10, (g2SplitInSO55 D).1 i j = 0 :=
    fun j hj i => hM24.2 i j (Or.inr hj)
  have hkill : ∀ j : Fin 10, j ∉ S24 →
      D.1 (r34ToImZorn (fin10ToR34 (Pi.single j 1))).1 = 0 := by
    intro j hj
    have hzero : fin10ToR34 (fun i => (g2SplitInSO55 D).1 i j) = 0 := by
      apply Prod.ext <;> funext k <;> fin_cases k <;> simp [fin10ToR34, hcol j hj]
    have hcol_eq : fin10ToR34 (fun i => (g2SplitInSO55 D).1 i j) =
        r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1
          (r34ToImZorn (fin10ToR34 (Pi.single j 1)))) := by
      have hmat : (fun i => (g2SplitInSO55 D).1 i j) =
          r34ToFin10 (r34ToImZorn.symm ((realSplitG2EquivStabilizer D).1
            (r34ToImZorn (fin10ToR34 (Pi.single j 1))))) := by
        funext i
        simp only [g2SplitInSO55, LieHom.comp_apply, LieSubalgebra.coe_inclusion,
          g2SplitInSO43, LieHom.coe_mk, mat10OfR34End, LinearMap.toMatrixAlgEquiv_apply,
          LinearMap.comp_apply, Pi.basisFun_repr, Pi.basisFun_apply]
        rfl
      rw [hmat, fin10ToR34_r34ToFin10]
    rw [hcol_eq] at hzero
    have him := congrArg (fun u : R34 => (r34ToImZorn u).1) hzero
    rw [r34ToImZorn.apply_symm_apply, map_zero] at him
    exact him
  have hz2 : D.1 { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] } = 0 := by
    have h := hkill 2 (by decide)
    have h2 : (r34ToImZorn (fin10ToR34 (Pi.single (2 : Fin 10) (1 : ℝ)))).1 =
        { a := 0, b := 0, x := ![0, 1, 0], y := ![0, -1, 0] } := by
      apply InfoGeometry.Canonical.ZornMatrix.ext
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
    rwa [h2] at h
  have hz3 : D.1 { a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] } = 0 := by
    have h := hkill 3 (by decide)
    have h3 : (r34ToImZorn (fin10ToR34 (Pi.single (3 : Fin 10) (1 : ℝ)))).1 =
        { a := 0, b := 0, x := ![0, 0, 1], y := ![0, 0, -1] } := by
      apply InfoGeometry.Canonical.ZornMatrix.ext
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
    rwa [h3] at h
  have hz6 : D.1 { a := 1, b := -1, x := 0, y := 0 } = 0 := by
    have h := hkill 6 (by decide)
    have h6 : (r34ToImZorn (fin10ToR34 (Pi.single (6 : Fin 10) (1 : ℝ)))).1 =
        { a := 1, b := -1, x := 0, y := 0 } := by
      apply InfoGeometry.Canonical.ZornMatrix.ext
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · simp [r34ToImZorn, fin10ToR34,
          InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
      · funext i; fin_cases i <;>
          simp [r34ToImZorn, fin10ToR34,
            InfoGeometry.Lie.SplitOctonionImaginaryAction.imaginaryCoordLinearEquiv_symm_val]
    rwa [h6] at h
  have hD0 : D = 0 := cz_generated_from_236 D hz2 hz3 hz6
  rw [hD0, map_zero]
  exact LieSubalgebra.zero_mem ⊥

theorem g2_map_inf_so24_eq_bot :
    g2SplitInSO55.range.map so55KreinLieSubalgebra.incl ⊓ so24Subalgebra = ⊥ := by
  have hrange : g2SplitInSO55.range.map so55KreinLieSubalgebra.incl =
      ((so55KreinLieSubalgebra.incl).comp g2SplitInSO55).range := by
    ext M
    constructor
    · rintro ⟨_, ⟨D, rfl⟩, rfl⟩
      exact ⟨D, rfl⟩
    · rintro ⟨D, rfl⟩
      exact ⟨g2SplitInSO55 D, ⟨D, rfl⟩, rfl⟩
  rw [hrange]
  exact g2_inf_so24_eq_bot

/-- `LieSubalgebra` wrapping `so55Submodule` from `FiveGradedSuperalgebraFamilies`. -/
def so55FiveGradedLie : LieSubalgebra ℝ (GLThreeSector 4 2 4 ℝ) :=
  { so55Submodule with
    lie_mem' := fun {X Y} hX hY => by
      have hXG : Xᵀ * G55 = -(G55 * X) := eq_neg_of_add_eq_zero_left hX
      have hYG : Yᵀ * G55 = -(G55 * Y) := eq_neg_of_add_eq_zero_left hY
      change (X * Y - Y * X)ᵀ * G55 + G55 * (X * Y - Y * X) = 0
      rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hXG, Matrix.mul_assoc, hYG,
        Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc Yᵀ, hYG,
        ← Matrix.mul_assoc Xᵀ, hXG, Matrix.neg_mul, Matrix.neg_mul, neg_neg,
        Matrix.mul_assoc G55 Y X, Matrix.mul_assoc G55 X Y]
      abel }

private def threeSectorToFin10 : ThreeSectorIdx 4 2 4 ≃ Fin 10 where
  toFun s := match s with
    | Sum.inl i => ⟨i.val, by omega⟩
    | Sum.inr (Sum.inl 0) => 4
    | Sum.inr (Sum.inl 1) => 9
    | Sum.inr (Sum.inr j) => ⟨j.val + 5, by omega⟩
  invFun k :=
    if h4 : k.val < 4 then Sum.inl ⟨k.val, h4⟩
    else if h4e : k.val = 4 then Sum.inr (Sum.inl 0)
    else if h9 : k.val < 9 then Sum.inr (Sum.inr ⟨k.val - 5, by omega⟩)
    else Sum.inr (Sum.inl 1)
  left_inv s := by
    rcases s with i | (i | j)
    · fin_cases i <;> simp [Fin.ext_iff]
    · fin_cases i <;> simp [Fin.ext_iff]
    · fin_cases j <;> simp [Fin.ext_iff]
  right_inv k := by
    fin_cases k <;> simp [Fin.ext_iff]

private def pParabZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if j.val < 5 then
      if i.val = j.val ∨ i.val = j.val + 5 then 1 else 0
    else
      if i.val + 5 = j.val then 1 else if i.val = j.val then -1 else 0

private def g55Fin10Z : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of fun i j =>
    if i.val + 5 = j.val ∨ j.val + 5 = i.val then 1 else 0

private def pParab : Matrix (Fin 10) (Fin 10) ℝ :=
  pParabZ.map (Int.castRingHom ℝ)

private def qParab : Matrix (Fin 10) (Fin 10) ℝ :=
  (1 / 2 : ℝ) • pParabᵀ

private lemma pParabZ_transpose_mul_pParabZ : pParabZᵀ * pParabZ = (2 : ℤ) • 1 := by
  decide

private lemma pParabZ_mul_pParabZ_transpose : pParabZ * pParabZᵀ = (2 : ℤ) • 1 := by
  decide

private lemma pParabZ_transpose_mul_g55Fin10Z_mul_pParabZ :
    pParabZᵀ * g55Fin10Z * pParabZ = (2 : ℤ) • J55Z := by
  decide

private lemma pParab_transpose_mul_pParab : pParabᵀ * pParab = (2 : ℝ) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    pParabZ_transpose_mul_pParabZ
  dsimp [pParab]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  refine h.trans ?_
  split_ifs <;> norm_num

private lemma pParab_mul_pParab_transpose : pParab * pParabᵀ = (2 : ℝ) • 1 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    pParabZ_mul_pParabZ_transpose
  dsimp [pParab]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  refine h.trans ?_
  split_ifs <;> norm_num

private lemma qParab_mul_pParab : qParab * pParab = 1 := by
  rw [qParab, smul_mul_assoc, pParab_transpose_mul_pParab, smul_smul]
  norm_num

private lemma pParab_mul_qParab : pParab * qParab = 1 := by
  rw [qParab, mul_smul_comm, pParab_mul_pParab_transpose, smul_smul]
  norm_num

private lemma reindex_threeSectorToFin10_G55 :
    Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 = g55Fin10Z.map (Int.castRingHom ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, G55, block3, eta0R, g55Fin10Z, threeSectorToFin10,
      Matrix.one_apply]

private lemma pParab_transpose_mul_G55Fin10_mul_pParab :
    pParabᵀ * Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 * pParab = (2 : ℝ) • J55 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 10) (Fin 10) ℤ => ((M i j : ℤ) : ℝ))
    pParabZ_transpose_mul_g55Fin10Z_mul_pParabZ
  rw [reindex_threeSectorToFin10_G55, J55_eq_map_J55Z]
  dsimp [pParab]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul] at h ⊢
  simpa using h

private lemma qParab_transpose_mul_J55_mul_qParab :
    qParabᵀ * J55 * qParab = (1 / 2 : ℝ) • Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 := by
  have h := congrArg (fun M => qParabᵀ * M * qParab) pParab_transpose_mul_G55Fin10_mul_pParab
  have hL : qParabᵀ * (pParabᵀ * Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 * pParab) *
      qParab = Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 := by
    have hQP : pParab * qParab = 1 := pParab_mul_qParab
    have hQP_T : qParabᵀ * pParabᵀ = 1 := by
      rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
    calc
      qParabᵀ * (pParabᵀ * Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 * pParab) * qParab
          = (qParabᵀ * pParabᵀ) * Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 *
              (pParab * qParab) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 := by
        rw [hQP_T, hQP, Matrix.one_mul, Matrix.mul_one]
  rw [hL, Matrix.mul_smul, Matrix.smul_mul] at h
  have hhalf := congrArg (fun M => (1 / 2 : ℝ) • M) h
  simpa [smul_smul] using hhalf.symm

/-- Ambient Lie isomorphism `Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ GLThreeSector 4 2 4 ℝ`. -/
def mat10KreinToThreeSectorLieEquiv :
    Matrix (Fin 10) (Fin 10) ℝ ≃ₗ⁅ℝ⁆ GLThreeSector 4 2 4 ℝ :=
  { toFun := fun A => Matrix.reindex threeSectorToFin10.symm threeSectorToFin10.symm
      (pParab * A * qParab)
    invFun := fun B => qParab * Matrix.reindex threeSectorToFin10 threeSectorToFin10 B * pParab
    left_inv := fun A => by
      dsimp only
      have hre : Matrix.reindex threeSectorToFin10 threeSectorToFin10
          (Matrix.reindex threeSectorToFin10.symm threeSectorToFin10.symm (pParab * A * qParab)) =
          pParab * A * qParab := by
        ext i j
        simp [Matrix.reindex_apply]
      rw [hre]
      calc
        qParab * (pParab * A * qParab) * pParab
            = (qParab * pParab) * A * (qParab * pParab) := by
              simp only [Matrix.mul_assoc]
        _ = A := by rw [qParab_mul_pParab, Matrix.one_mul, Matrix.mul_one]
    right_inv := fun B => by
      dsimp only
      have hmul : pParab * (qParab * Matrix.reindex threeSectorToFin10 threeSectorToFin10 B * pParab) *
          qParab = Matrix.reindex threeSectorToFin10 threeSectorToFin10 B := by
        calc
          pParab * (qParab * Matrix.reindex threeSectorToFin10 threeSectorToFin10 B * pParab) * qParab
              = (pParab * qParab) * Matrix.reindex threeSectorToFin10 threeSectorToFin10 B *
                  (pParab * qParab) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.reindex threeSectorToFin10 threeSectorToFin10 B := by
            rw [pParab_mul_qParab, Matrix.one_mul, Matrix.mul_one]
      rw [hmul]
      ext p q
      simp [Matrix.reindex_apply]
    map_add' := fun A B => by
      change Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * (A + B) * qParab) =
        Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * A * qParab) +
          Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * B * qParab)
      rw [← map_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun r A => by
      change Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * (r • A) * qParab) =
        r • Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * A * qParab)
      rw [← map_smul, Matrix.mul_smul, Matrix.smul_mul]
    map_lie' := fun {A B} => by
      change Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm
          (pParab * (A * B - B * A) * qParab) =
        Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * A * qParab) *
          Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * B * qParab) -
        Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * B * qParab) *
          Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm (pParab * A * qParab)
      rw [← map_mul, ← map_mul, ← map_sub]
      congr 1
      calc
        pParab * (A * B - B * A) * qParab
            = pParab * (A * B) * qParab - pParab * (B * A) * qParab := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
        _ = (pParab * A * 1 * B * qParab) - (pParab * B * 1 * A * qParab) := by
              simp only [Matrix.mul_assoc, Matrix.one_mul]
        _ = (pParab * A * (qParab * pParab) * B * qParab) -
              (pParab * B * (qParab * pParab) * A * qParab) := by
              rw [qParab_mul_pParab]
        _ = (pParab * A * qParab) * (pParab * B * qParab) -
              (pParab * B * qParab) * (pParab * A * qParab) := by
              simp only [Matrix.mul_assoc] }

private lemma pParab_conj_skew {m : Type*} [Fintype m] [DecidableEq m]
    (P Q A M : Matrix m m ℝ)
    (hPQ : Q * P = 1) (hA : Aᵀ * M + M * A = 0) :
    (P * A * Q)ᵀ * ((2 : ℝ) • (Qᵀ * M * Q)) +
      ((2 : ℝ) • (Qᵀ * M * Q)) * (P * A * Q) = 0 := by
  have hPQ_T : Pᵀ * Qᵀ = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have h1 : (P * A * Q)ᵀ * ((2 : ℝ) • (Qᵀ * M * Q)) =
      (2 : ℝ) • (Qᵀ * (Aᵀ * M) * Q) := by
    rw [Matrix.mul_smul, Matrix.transpose_mul, Matrix.transpose_mul]
    congr 1
    calc
      Qᵀ * (Aᵀ * Pᵀ) * (Qᵀ * M * Q)
          = Qᵀ * (Aᵀ * ((Pᵀ * Qᵀ) * (M * Q))) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * (Aᵀ * M)) * Q := by rw [hPQ_T, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have h2 : ((2 : ℝ) • (Qᵀ * M * Q)) * (P * A * Q) =
      (2 : ℝ) • (Qᵀ * (M * A) * Q) := by
    rw [Matrix.smul_mul]
    congr 1
    calc
      (Qᵀ * M * Q) * (P * A * Q)
          = Qᵀ * (M * ((Q * P) * (A * Q))) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * (M * A)) * Q := by rw [hPQ, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, hA,
    Matrix.mul_zero, Matrix.zero_mul, smul_zero]

private lemma qParab_conj_skew {m : Type*} [Fintype m] [DecidableEq m]
    (P Q B G : Matrix m m ℝ)
    (hQP : P * Q = 1) (hB : Bᵀ * G + G * B = 0) :
    (Q * B * P)ᵀ * ((1 / 2 : ℝ) • (Pᵀ * G * P)) +
      ((1 / 2 : ℝ) • (Pᵀ * G * P)) * (Q * B * P) = 0 := by
  have hQP_T : Qᵀ * Pᵀ = 1 := by
    rw [← Matrix.transpose_mul, hQP, Matrix.transpose_one]
  have h1 : (Q * B * P)ᵀ * ((1 / 2 : ℝ) • (Pᵀ * G * P)) =
      (1 / 2 : ℝ) • (Pᵀ * (Bᵀ * G) * P) := by
    rw [Matrix.mul_smul, Matrix.transpose_mul, Matrix.transpose_mul]
    congr 1
    calc
      Pᵀ * (Bᵀ * Qᵀ) * (Pᵀ * G * P)
          = Pᵀ * (Bᵀ * ((Qᵀ * Pᵀ) * (G * P))) := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (Bᵀ * G)) * P := by rw [hQP_T, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have h2 : ((1 / 2 : ℝ) • (Pᵀ * G * P)) * (Q * B * P) =
      (1 / 2 : ℝ) • (Pᵀ * (G * B) * P) := by
    rw [Matrix.smul_mul]
    congr 1
    calc
      (Pᵀ * G * P) * (Q * B * P)
          = Pᵀ * (G * ((P * Q) * (B * P))) := by simp only [Matrix.mul_assoc]
      _ = (Pᵀ * (G * B)) * P := by rw [hQP, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  rw [h1, h2, ← smul_add, ← Matrix.add_mul, ← Matrix.mul_add, hB,
    Matrix.mul_zero, Matrix.zero_mul, smul_zero]

/-- Explicit Lie algebra isomorphism `so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55FiveGradedLie`
bridging `so55KreinLieSubalgebra` directly to `so55Obj` in `FiveGradedSuperalgebraFamilies`. -/
def so55KreinEquivFiveGraded : so55KreinLieSubalgebra ≃ₗ⁅ℝ⁆ so55FiveGradedLie where
  toFun A := ⟨mat10KreinToThreeSectorLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ), by
    change (mat10KreinToThreeSectorLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ))ᵀ * G55 +
        G55 * mat10KreinToThreeSectorLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ) = 0
    have hG : Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 =
        (2 : ℝ) • (qParabᵀ * J55 * qParab) := by
      rw [qParab_transpose_mul_J55_mul_qParab, smul_smul]; norm_num
    have hpre : (pParab * (A : Matrix (Fin 10) (Fin 10) ℝ) * qParab)ᵀ *
          Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 +
        Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 *
          (pParab * (A : Matrix (Fin 10) (Fin 10) ℝ) * qParab) = 0 := by
      rw [hG]
      exact pParab_conj_skew pParab qParab (A : Matrix (Fin 10) (Fin 10) ℝ) J55
        qParab_mul_pParab A.2
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm) hpre
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm
          (pParab * (A : Matrix (Fin 10) (Fin 10) ℝ) * qParab)ᵀ =
        (mat10KreinToThreeSectorLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ))ᵀ := by
      ext p q
      rfl
    have hG' : Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm
          (Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55) = G55 := by
      ext p q
      simp [Matrix.reindexAlgEquiv, Matrix.reindex_apply]
    have hM : Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10.symm
          (pParab * (A : Matrix (Fin 10) (Fin 10) ℝ) * qParab) =
        mat10KreinToThreeSectorLieEquiv (A : Matrix (Fin 10) (Fin 10) ℝ) := rfl
    change _ = 0 at he
    rw [hT, hG', hM] at he
    exact he⟩
  invFun B := ⟨mat10KreinToThreeSectorLieEquiv.symm (B : GLThreeSector 4 2 4 ℝ), by
    change (mat10KreinToThreeSectorLieEquiv.symm (B : GLThreeSector 4 2 4 ℝ))ᵀ * J55 +
        J55 * mat10KreinToThreeSectorLieEquiv.symm (B : GLThreeSector 4 2 4 ℝ) = 0
    have hB : (B : GLThreeSector 4 2 4 ℝ)ᵀ * G55 + G55 * (B : GLThreeSector 4 2 4 ℝ) = 0 := B.2
    have he := congrArg (Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10) hB
    rw [map_add, map_mul, map_mul, map_zero] at he
    have hT : Matrix.reindexAlgEquiv ℝ ℝ threeSectorToFin10 (B : GLThreeSector 4 2 4 ℝ)ᵀ =
        (Matrix.reindex threeSectorToFin10 threeSectorToFin10 (B : GLThreeSector 4 2 4 ℝ))ᵀ := by
      ext i j
      rfl
    rw [hT] at he
    let B' := Matrix.reindex threeSectorToFin10 threeSectorToFin10 (B : GLThreeSector 4 2 4 ℝ)
    let G' := Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55
    have hJ : (1 / 2 : ℝ) • (pParabᵀ * G' * pParab) = J55 := by
      change (1 / 2 : ℝ) • (pParabᵀ * Matrix.reindex threeSectorToFin10 threeSectorToFin10 G55 *
        pParab) = J55
      rw [pParab_transpose_mul_G55Fin10_mul_pParab, smul_smul]
      norm_num
    have hpre : (qParab * B' * pParab)ᵀ * J55 + J55 * (qParab * B' * pParab) = 0 := by
      rw [← hJ]
      exact qParab_conj_skew pParab qParab B' G' pParab_mul_qParab he
    have hM : qParab * B' * pParab =
        mat10KreinToThreeSectorLieEquiv.symm (B : GLThreeSector 4 2 4 ℝ) := rfl
    rw [hM] at hpre
    exact hpre⟩
  left_inv A := by
    apply Subtype.ext
    exact mat10KreinToThreeSectorLieEquiv.left_inv (A : Matrix (Fin 10) (Fin 10) ℝ)
  right_inv B := by
    apply Subtype.ext
    exact mat10KreinToThreeSectorLieEquiv.right_inv (B : GLThreeSector 4 2 4 ℝ)
  map_add' A₁ A₂ := by
    apply Subtype.ext
    exact mat10KreinToThreeSectorLieEquiv.map_add (A₁ : Matrix (Fin 10) (Fin 10) ℝ) A₂
  map_smul' c A := by
    apply Subtype.ext
    exact mat10KreinToThreeSectorLieEquiv.map_smul c (A : Matrix (Fin 10) (Fin 10) ℝ)
  map_lie' {A₁ A₂} := by
    apply Subtype.ext
    exact LieEquiv.map_lie mat10KreinToThreeSectorLieEquiv (A₁ : Matrix (Fin 10) (Fin 10) ℝ) A₂

theorem so55_five_graded_lie_matches_so55_obj :
    (so55FiveGradedLie : Submodule ℝ (GLThreeSector 4 2 4 ℝ)) = so55Obj.sub ∧
    Module.finrank ℝ ↥so55FiveGradedLie = 45 ∧
    (∀ (p q : Bool) (X Y : so55FiveGradedLie),
      (⁅X, Y⁆ : so55FiveGradedLie).1 = gradedBracket so55Obj.isSuperalgebra p q X.1 Y.1) :=
  ⟨rfl,
   by rw [← so55KreinEquivFiveGraded.toLinearEquiv.finrank_eq, so55KreinLieSubalgebra_finrank],
   fun _ _ _ _ => rfl⟩

end Flag5OrthogonalAndConformalChain

end InfoGeometry.PureMath.G22TrialityAndOrthogonalChain
