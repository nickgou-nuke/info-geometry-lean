/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import InfoGeometry.OperatorAlgebra.RecursivePeirceTowerMartingale
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Universal Adjoint Quintic, Krein Corner Guardrail, Feshbach Reduction & Tower Entropy

This file extends, and does not redefine, the generic finite Peirce partition,
refinement, pinching, and block grading from
`RecursivePeirceTowerMartingale.lean`:

1. **Universal Adjoint Quintic & Block Eigenvalues (`[Ring A]`)**:
   For a `Fin 3` Peirce partition `P`, `gradingOp P := P.proj 2 - P.proj 0` satisfies
   `H^3 = H`, acts on each `P.peirceBlock i j X` and `P.grade5 k X` by its integer
   weight `(i : ℤ) - (j : ℤ)`, and obeys the universal Kantor–Tanaka quintic
   `(ad (gradingOp P))^[5] X - (5 : ℤ) • (ad (gradingOp P))^[3] X + (4 : ℤ) • ad (gradingOp P) X = 0`.
2. **Krein Non-Degeneracy Witness & Corner Involution (`[Ring A] [StarRing A]`)**:
   Corner restriction `sliceKrein η p := p * η * p` has trivial radical under a certified
   left corner inverse, squares to `p` when `[p, η] = 0`, and lifts via `+ (1 - p)` to a unit.
3. **Algebraic Schur / Feshbach Reduction (`[Ring A]`)**:
   Kernel vectors `H * ψ = 0` eliminate `(1 - p) * ψ` via a certified complement left-inverse
   `Gqq` and reduce to `feshbachEff p H Gqq * (p * ψ) = 0`.
4. **Pythagorean Hilbert–Schmidt Identity, Tsallis-2 Monotonicity & TTN Error Split**:
   Over `[Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]` with a cyclic positive
   linear functional `τ`, Peirce pinching obeys an exact Pythagorean `L²` decomposition,
   refinement monotonicity of Tsallis-2 entropy `tsallis2 τ X := τ X - τ (star X * X)`,
   and an exact two-scale tree-tensor-network (TTN) truncation error splitting.
-/

namespace InfoGeometry.OperatorAlgebra.PeirceRefinementTowerAndFiveGrading

open InfoGeometry.OperatorAlgebra.RecursivePeirceTower

section QuinticAndFeshbach

variable {A : Type*} [Ring A]

/-- The commutator action of `H` on the associative ring. -/
def adH (H X : A) : A := H * X - X * H

/-- Alias for the commutator operator `ad H X = [H, X]`. -/
def ad (H X : A) : A := H * X - X * H

lemma ad_eq_adH (H X : A) : ad H X = adH H X := rfl

lemma ad_add (H X Y : A) : ad H (X + Y) = ad H X + ad H Y := by
  dsimp [ad]
  noncomm_ring

lemma ad_zero (H : A) : ad H 0 = 0 := by
  dsimp [ad]
  simp

lemma ad_zsmul (H : A) (k : ℤ) (X : A) : ad H (k • X) = k • ad H X := by
  dsimp [ad]
  simp only [zsmul_eq_mul, mul_sub]
  rw [← mul_assoc H (k : A) X, ← Int.cast_comm k H, mul_assoc (k : A) H X,
    mul_assoc (k : A) X H]

lemma ad_sum {κ : Type*} (s : Finset κ) (H : A) (f : κ → A) :
    ad H (∑ x ∈ s, f x) = ∑ x ∈ s, ad H (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ad_zero]
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ad_add, ih, Finset.sum_insert ha]

/-- Expanding the third iterate of the commutator action. -/
theorem adH_iterate_three (H X : A) :
    adH H (adH H (adH H X)) =
      H ^ 3 * X - 3 * (H ^ 2 * X * H) + 3 * (H * X * H ^ 2) - X * H ^ 3 := by
  dsimp [adH]
  noncomm_ring

/-- Expanding the fifth iterate of the commutator action. -/
theorem adH_iterate_five (H X : A) :
    adH H (adH H (adH H (adH H (adH H X)))) =
      H ^ 5 * X - 5 * (H ^ 4 * X * H) + 10 * (H ^ 3 * X * H ^ 2) -
        10 * (H ^ 2 * X * H ^ 3) + 5 * (H * X * H ^ 4) - X * H ^ 5 := by
  dsimp [adH]
  noncomm_ring

/-- If `H³ = H`, the commutator action is annihilated by
`t⁵ - 5t³ + 4t` (whose integer roots are `{-2, -1, 0, 1, 2}`). -/
theorem adH_quintic_of_cube_self (H X : A) (hH : H ^ 3 = H) :
    adH H (adH H (adH H (adH H (adH H X)))) -
        5 • adH H (adH H (adH H X)) + 4 • adH H X = 0 := by
  have h4 : H ^ 4 = H ^ 2 := by
    calc
      H ^ 4 = H ^ 3 * H := by rw [pow_succ]
      _ = H * H := by rw [hH]
      _ = H ^ 2 := by rw [pow_two]
  have h5 : H ^ 5 = H := by
    calc
      H ^ 5 = H ^ 4 * H := by rw [pow_succ]
      _ = H ^ 2 * H := by rw [h4]
      _ = H ^ 3 := by rw [← pow_succ]
      _ = H := hH
  rw [adH_iterate_five, adH_iterate_three]
  dsimp [adH]
  simp only [hH, h4, h5, nsmul_eq_mul, Nat.cast_ofNat]
  noncomm_ring

/-- The diagonal grading element for a three-part Peirce partition, with
weights `-1, 0, 1` on the indexed slices. -/
def peirceH5 (P : PeircePartition A (Fin 3)) : A := P.proj 2 - P.proj 0

/-- Alias for the 5-grading Cartan element `P.proj 2 - P.proj 0`. -/
def gradingOp (P : PeircePartition A (Fin 3)) : A := P.proj 2 - P.proj 0

lemma gradingOp_eq_peirceH5 (P : PeircePartition A (Fin 3)) :
    gradingOp P = peirceH5 P := rfl

/-- Orthogonality and idempotence imply that the three-slice grading element
satisfies the cubic relation needed by the universal commutator theorem. -/
theorem peirceH5_cube (P : PeircePartition A (Fin 3)) :
    peirceH5 P ^ 3 = peirceH5 P := by
  have h02 : P.proj 0 * P.proj 2 = 0 := P.orthog (i := 0) (j := 2) (by decide)
  have h20 : P.proj 2 * P.proj 0 = 0 := P.orthog (i := 2) (j := 0) (by decide)
  have hsq : peirceH5 P * peirceH5 P = P.proj 0 + P.proj 2 := by
    unfold peirceH5
    calc
      (P.proj 2 - P.proj 0) * (P.proj 2 - P.proj 0) =
          P.proj 2 * P.proj 2 - P.proj 2 * P.proj 0 -
            P.proj 0 * P.proj 2 + P.proj 0 * P.proj 0 := by noncomm_ring
      _ = P.proj 0 + P.proj 2 := by
        rw [P.idem, P.idem, h20, h02]
        abel
  calc
    peirceH5 P ^ 3 = peirceH5 P ^ 2 * peirceH5 P := by rw [pow_succ]
    _ = (P.proj 0 + P.proj 2) * (P.proj 2 - P.proj 0) := by rw [pow_two, hsq]; rfl
    _ = P.proj 2 - P.proj 0 := by
      calc
        (P.proj 0 + P.proj 2) * (P.proj 2 - P.proj 0) =
            P.proj 0 * P.proj 2 - P.proj 0 * P.proj 0 +
              P.proj 2 * P.proj 2 - P.proj 2 * P.proj 0 := by noncomm_ring
        _ = P.proj 2 - P.proj 0 := by
          rw [h02, P.idem, P.idem, h20]
          abel
    _ = peirceH5 P := rfl

/-- **Universal three-slice Kantor--Tanaka identity**: for any associative
ring and complete orthogonal `Fin 3` Peirce family, the commutator with
`P₂ - P₀` satisfies `ad_H⁵ - 5 ad_H³ + 4 ad_H = 0`. -/
theorem peirce_adH5_quintic (P : PeircePartition A (Fin 3)) (X : A) :
    adH (peirceH5 P) (adH (peirceH5 P)
      (adH (peirceH5 P) (adH (peirceH5 P) (adH (peirceH5 P) X)))) -
        5 • adH (peirceH5 P) (adH (peirceH5 P) (adH (peirceH5 P) X)) +
        4 • adH (peirceH5 P) X = 0 :=
  adH_quintic_of_cube_self (peirceH5 P) X (peirceH5_cube P)

/-- Each Peirce block `P_i X P_j` is an eigenvector of `ad (gradingOp P)` with
integer eigenvalue `(i : ℤ) - (j : ℤ)`. -/
lemma ad_gradingOp_peirceBlock (P : PeircePartition A (Fin 3)) (i j : Fin 3) (X : A) :
    ad (gradingOp P) (P.peirceBlock i j X) =
      ((i : ℤ) - (j : ℤ)) • P.peirceBlock i j X := by
  dsimp [ad, gradingOp, PeircePartition.peirceBlock]
  have hmul : ∀ a b : Fin 3, P.proj a * P.proj b = if a = b then P.proj a else 0 :=
    P.mul_eq_ite
  have hleft :
      (P.proj 2 - P.proj 0) * (P.proj i * X * P.proj j) =
        ((P.proj 2 * P.proj i) - (P.proj 0 * P.proj i)) * X * P.proj j := by
    noncomm_ring
  have hright :
      (P.proj i * X * P.proj j) * (P.proj 2 - P.proj 0) =
        P.proj i * X * ((P.proj j * P.proj 2) - (P.proj j * P.proj 0)) := by
    noncomm_ring
  rw [hleft, hright]
  fin_cases i <;> fin_cases j <;> dsimp only <;>
    simp [hmul] <;>
    noncomm_ring

/-- Every grade-`k` component `P.grade5 k X` is an exact `k`-eigenvector of
`ad (gradingOp P)`. -/
lemma ad_gradingOp_grade5 (P : PeircePartition A (Fin 3)) (k : ℤ) (X : A) :
    ad (gradingOp P) (P.grade5 k X) = k • P.grade5 k X := by
  unfold PeircePartition.grade5
  rw [ad_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ad_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (i : ℤ) - (j : ℤ) = k
  · simp [h, ad_gradingOp_peirceBlock]
  · simp [h, ad_zero]

/-- Iterate form of the universal Kantor–Tanaka quintic identity for `ad (gradingOp P)`. -/
theorem ad_gradingOp_quintic (P : PeircePartition A (Fin 3)) (X : A) :
    (ad (gradingOp P))^[5] X - (5 : ℤ) • (ad (gradingOp P))^[3] X +
      (4 : ℤ) • ad (gradingOp P) X = 0 := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, ad_eq_adH,
    gradingOp_eq_peirceH5]
  have h5 : (5 : ℤ) • adH (peirceH5 P) (adH (peirceH5 P) (adH (peirceH5 P) X)) =
      (5 : ℕ) • adH (peirceH5 P) (adH (peirceH5 P) (adH (peirceH5 P) X)) :=
    natCast_zsmul _ 5
  have h4 : (4 : ℤ) • adH (peirceH5 P) X = (4 : ℕ) • adH (peirceH5 P) X :=
    natCast_zsmul _ 4
  rw [h5, h4]
  exact peirce_adH5_quintic P X

/-! ## Algebraic Schur / Feshbach Reduction on a 2-Part Peirce Cut -/

/-- Effective Feshbach–Schur operator on the model subspace `ran p`. -/
def feshbachEff (p H Gqq : A) : A :=
  p * H * p - (p * H * (1 - p)) * Gqq * ((1 - p) * H * p)

/-- Elimination of the complement projection `(1 - p) * ψ` for a kernel vector
`H * ψ = 0`, given a certified left corner inverse `Gqq` on `ran (1 - p)`. -/
theorem feshbach_complement_eq {p H Gqq ψ : A}
    (hp : p * p = p)
    (hGleft : Gqq * ((1 - p) * H * (1 - p)) = 1 - p)
    (hker : H * ψ = 0) :
    (1 - p) * ψ = -(Gqq * ((1 - p) * H * p) * (p * ψ)) := by
  have hsplit : ((1 - p) * H * p) * (p * ψ) + ((1 - p) * H * (1 - p)) * ψ =
      (1 - p) * (H * (p * ψ + (1 - p) * ψ)) := by
    calc
      ((1 - p) * H * p) * (p * ψ) + ((1 - p) * H * (1 - p)) * ψ
          = (1 - p) * H * (p * p) * ψ + (1 - p) * H * ((1 - p) * ψ) := by noncomm_ring
      _ = (1 - p) * H * p * ψ + (1 - p) * H * ((1 - p) * ψ) := by rw [hp]
      _ = (1 - p) * (H * (p * ψ + (1 - p) * ψ)) := by noncomm_ring
  have hdecomp : p * ψ + (1 - p) * ψ = ψ := by noncomm_ring
  rw [hdecomp, hker, mul_zero] at hsplit
  have h1 : Gqq * (((1 - p) * H * p) * (p * ψ) + ((1 - p) * H * (1 - p)) * ψ) = 0 := by
    rw [hsplit, mul_zero]
  have h2 : Gqq * ((1 - p) * H * p) * (p * ψ) + (1 - p) * ψ = 0 := by
    calc
      Gqq * ((1 - p) * H * p) * (p * ψ) + (1 - p) * ψ
          = Gqq * (((1 - p) * H * p) * (p * ψ)) + (Gqq * ((1 - p) * H * (1 - p))) * ψ := by
              rw [hGleft, mul_assoc]
      _ = Gqq * (((1 - p) * H * p) * (p * ψ) + ((1 - p) * H * (1 - p)) * ψ) := by
              noncomm_ring
      _ = 0 := h1
  exact eq_neg_of_add_eq_zero_right h2

/-- Effective Feshbach–Schur equation on the projected component `p * ψ`. -/
theorem feshbach_effective_ker {p H Gqq ψ : A}
    (hp : p * p = p)
    (hGleft : Gqq * ((1 - p) * H * (1 - p)) = 1 - p)
    (hker : H * ψ = 0) :
    feshbachEff p H Gqq * (p * ψ) = 0 := by
  have hcomp := feshbach_complement_eq hp hGleft hker
  have hp_sub : p * H * (p * ψ + (1 - p) * ψ) = 0 := by
    have hdecomp : p * ψ + (1 - p) * ψ = ψ := by noncomm_ring
    rw [hdecomp, mul_assoc, hker, mul_zero]
  have h1 : (p * H * p) * (p * ψ) + (p * H * (1 - p)) * ((1 - p) * ψ) = 0 := by
    calc
      (p * H * p) * (p * ψ) + (p * H * (1 - p)) * ((1 - p) * ψ)
          = p * H * ((p * p) * ψ + (1 - p) * ((1 - p) * ψ)) := by noncomm_ring
      _ = p * H * (p * ψ + (1 - p) * ψ) := by
          have hcomp2 : (1 - p) * ((1 - p) * ψ) = (1 - p) * ψ := by
            calc
              (1 - p) * ((1 - p) * ψ) = ((1 - p) * (1 - p)) * ψ := by rw [← mul_assoc]
              _ = (1 - p) * ψ := by
                  have hidem : (1 - p) * (1 - p) = 1 - p := by
                    calc
                      (1 - p) * (1 - p) = 1 - 2 * p + p * p := by noncomm_ring
                      _ = 1 - 2 * p + p := by rw [hp]
                      _ = 1 - p := by noncomm_ring
                  rw [hidem]
          rw [hp, hcomp2]
      _ = 0 := hp_sub
  rw [hcomp] at h1
  calc
    feshbachEff p H Gqq * (p * ψ)
        = (p * H * p) * (p * ψ) - ((p * H * (1 - p)) * Gqq * ((1 - p) * H * p)) * (p * ψ) := by
            dsimp [feshbachEff]
            noncomm_ring
    _ = (p * H * p) * (p * ψ) + (p * H * (1 - p)) * -(Gqq * ((1 - p) * H * p) * (p * ψ)) := by
            noncomm_ring
    _ = 0 := h1

end QuinticAndFeshbach

/-! ## Krein Non-Degeneracy Witness & Corner Involution -/

section KreinCorner

variable {A : Type*} [Ring A] [StarRing A]

/-- Corner compression of a Krein fundamental symmetry `η` onto slice `ran p`. -/
def sliceKrein (η p : A) : A := p * η * p

omit [StarRing A] in
/-- A certified left corner inverse makes the compressed Krein form nondegenerate:
every radical vector in `ran p` is zero. This does not assert that the slice has
no nonzero isotropic vectors. -/
theorem sliceKrein_nondegenerate_of_inv {η p q : A}
    (hq : q * sliceKrein η p = p) {x : A} (hpx : p * x = x)
    (hzero : sliceKrein η p * x = 0) : x = 0 := by
  calc
    x = p * x := hpx.symm
    _ = (q * sliceKrein η p) * x := by rw [hq]
    _ = q * (sliceKrein η p * x) := by rw [mul_assoc]
    _ = 0 := by rw [hzero, mul_zero]

omit [StarRing A] in
/-- When a slice idempotent `p` commutes with `η`, `sliceKrein η p` squares to `p`. -/
theorem sliceKrein_sq_of_comm {η p : A}
    (hη : η * η = 1) (hp : p * p = p) (hcomm : p * η = η * p) :
    sliceKrein η p * sliceKrein η p = p := by
  dsimp [sliceKrein]
  calc
    (p * η * p) * (p * η * p)
        = p * η * (p * p) * η * p := by noncomm_ring
    _ = p * (η * p) * (η * p) := by
        rw [hp]
        noncomm_ring
    _ = p * (p * η) * (η * p) := by rw [hcomm]
    _ = (p * p) * (η * η) * p := by noncomm_ring
    _ = p := by rw [hp, hη, mul_one, hp]

omit [StarRing A] in
/-- Extending a commuting slice Krein involution by `1 - p` produces a self-inverse
global unit in `A`. -/
theorem sliceKrein_ext_isUnit {η p : A}
    (hη : η * η = 1) (hp : p * p = p) (hcomm : p * η = η * p) :
    IsUnit (sliceKrein η p + (1 - p)) := by
  have hsq : sliceKrein η p * sliceKrein η p = p :=
    sliceKrein_sq_of_comm hη hp hcomm
  have hl : sliceKrein η p * (1 - p) = 0 := by
    dsimp [sliceKrein]
    calc
      p * η * p * (1 - p) = p * η * (p - p * p) := by noncomm_ring
      _ = 0 := by rw [hp, sub_self, mul_zero]
  have hr : (1 - p) * sliceKrein η p = 0 := by
    dsimp [sliceKrein]
    calc
      (1 - p) * (p * η * p) = (p - p * p) * η * p := by noncomm_ring
      _ = 0 := by rw [hp, sub_self, zero_mul, zero_mul]
  have h1p : (1 - p) * (1 - p) = 1 - p := by
    calc
      (1 - p) * (1 - p) = 1 - 2 * p + p * p := by noncomm_ring
      _ = 1 - 2 * p + p := by rw [hp]
      _ = 1 - p := by noncomm_ring
  have hinv : (sliceKrein η p + (1 - p)) * (sliceKrein η p + (1 - p)) = 1 := by
    calc
      (sliceKrein η p + (1 - p)) * (sliceKrein η p + (1 - p))
          = sliceKrein η p * sliceKrein η p + sliceKrein η p * (1 - p) +
              (1 - p) * sliceKrein η p + (1 - p) * (1 - p) := by noncomm_ring
      _ = p + 0 + 0 + (1 - p) := by rw [hsq, hl, hr, h1p]
      _ = 1 := by abel
  exact ⟨⟨sliceKrein η p + (1 - p), sliceKrein η p + (1 - p), hinv, hinv⟩, rfl⟩

end KreinCorner

/-! ## Pythagorean Hilbert–Schmidt Identity, Tsallis-2 Monotonicity & TTN Error Split -/

section TowerEntropyAndTTN

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

omit [Algebra ℝ A] [StarModule ℝ A] in
/-- Self-adjoint Peirce projectors make `P.pinch` commute with `star`. -/
lemma pinch_star {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (hsa : ∀ i, star (P.proj i) = P.proj i) (X : A) :
    star (P.pinch X) = P.pinch (star X) := by
  unfold PeircePartition.pinch
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [star_mul, hsa i, mul_assoc]

private lemma trace_pinch_mul_pinch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (U V : A) :
    τ (P.pinch U * P.pinch V) = τ (P.pinch U * V) := by
  have h1 := (P.trace_pinch_mul τ.toAddMonoidHom hcyc (P.pinch U) V).symm
  change τ (P.pinch U * P.pinch V) = τ (P.pinch (P.pinch U) * V) at h1
  rw [P.pinch_idem] at h1
  exact h1

private lemma trace_pinch_orthog_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (U V : A) :
    τ (P.pinch U * (V - P.pinch V)) = 0 := by
  rw [mul_sub, map_sub, trace_pinch_mul_pinch P τ hcyc U V, sub_self]

private lemma trace_pinch_orthog_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a)) (U V : A) :
    τ ((V - P.pinch V) * P.pinch U) = 0 := by
  rw [hcyc]
  exact trace_pinch_orthog_right P τ hcyc U V

/-- **Pythagorean Hilbert–Schmidt Identity**: self-adjoint Peirce pinching decomposes
`τ (X^* X)` orthogonally into coherent pinched energy and off-diagonal coherence energy. -/
theorem tracial_pythagorean_pinch {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hsa : ∀ i, star (P.proj i) = P.proj i) (X : A) :
    τ (star X * X) =
      τ (star (P.pinch X) * P.pinch X) +
        τ (star (X - P.pinch X) * (X - P.pinch X)) := by
  have hsplit : X = P.pinch X + (X - P.pinch X) := by abel
  have hexp :
      star X * X =
        star (P.pinch X) * P.pinch X +
          star (P.pinch X) * (X - P.pinch X) +
          star (X - P.pinch X) * P.pinch X +
          star (X - P.pinch X) * (X - P.pinch X) := by
    calc
      star X * X = star (P.pinch X + (X - P.pinch X)) * (P.pinch X + (X - P.pinch X)) := by
          rw [← hsplit]
      _ = (star (P.pinch X) + star (X - P.pinch X)) * (P.pinch X + (X - P.pinch X)) := by
          rw [star_add]
      _ = star (P.pinch X) * P.pinch X +
            star (P.pinch X) * (X - P.pinch X) +
            star (X - P.pinch X) * P.pinch X +
            star (X - P.pinch X) * (X - P.pinch X) := by noncomm_ring
  have hc1 : τ (star (P.pinch X) * (X - P.pinch X)) = 0 := by
    rw [pinch_star P hsa X]
    exact trace_pinch_orthog_right P τ hcyc (star X) X
  have hc2 : τ (star (X - P.pinch X) * P.pinch X) = 0 := by
    rw [star_sub, pinch_star P hsa X]
    exact trace_pinch_orthog_left P τ hcyc X (star X)
  rw [hexp, map_add, map_add, map_add, hc1, hc2]
  abel

/-- Pinching contracts the Hilbert–Schmidt norm squared for every positive cyclic trace. -/
theorem tracial_pinch_norm_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    (hsa : ∀ i, star (P.proj i) = P.proj i) (X : A) :
    τ (star (P.pinch X) * P.pinch X) ≤ τ (star X * X) := by
  have hpy := tracial_pythagorean_pinch P τ hcyc hsa X
  have hnn := hpos (X - P.pinch X)
  linarith

/-- Noncommutative Tsallis-2 / linear entropy relative to `τ`: `S₂(X) = τ(X) - τ(X^* X)`. -/
def tsallis2 (τ : A →ₗ[ℝ] ℝ) (X : A) : ℝ := τ X - τ (star X * X)

/-- Self-adjoint Peirce pinching monotonically increases Tsallis-2 entropy. -/
theorem tsallis2_pinch_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : PeircePartition A ι) (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    (hsa : ∀ i, star (P.proj i) = P.proj i) (X : A) :
    tsallis2 τ X ≤ tsallis2 τ (P.pinch X) := by
  unfold tsallis2
  have htr : τ (P.pinch X) = τ X := P.trace_pinch τ.toAddMonoidHom hcyc X
  have hnorm := tracial_pinch_norm_sq_le P τ hcyc hpos hsa X
  linarith

/-- **Bratteli Tower Entropy Monotonicity**: finer self-adjoint Peirce partitions `Q`
yield greater or equal Tsallis-2 entropy than coarse partitions `P`. -/
theorem tsallis2_tower_monotone {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : PeircePartition A ι} {Q : PeircePartition A κ} (hR : PeircePartition.Refines P Q)
    (τ : A →ₗ[ℝ] ℝ) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hpos : ∀ a : A, 0 ≤ τ (star a * a))
    (hQsa : ∀ j, star (Q.proj j) = Q.proj j) (X : A) :
    tsallis2 τ (P.pinch X) ≤ tsallis2 τ (Q.pinch X) := by
  have hle := tsallis2_pinch_ge Q τ hcyc hpos hQsa (P.pinch X)
  rwa [P.pinch_comp_of_refines_left hR X] at hle

/-- **Multi-Scale TTN Refinement Error Split**: total truncation error of fine pinching `Q`
decomposes orthogonally into coarse error plus inter-scale refinement error. -/
theorem tracial_refinement_error_split {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {P : PeircePartition A ι} {Q : PeircePartition A κ} (hR : PeircePartition.Refines P Q)
    (τ : A →ₗ[ℝ] ℝ) (hcyc : ∀ a b : A, τ (a * b) = τ (b * a))
    (hPsa : ∀ i, star (P.proj i) = P.proj i)
    (hQsa : ∀ j, star (Q.proj j) = Q.proj j) (X : A) :
    τ (star (X - Q.pinch X) * (X - Q.pinch X)) =
      τ (star (X - P.pinch X) * (X - P.pinch X)) +
        τ (star (P.pinch X - Q.pinch X) * (P.pinch X - Q.pinch X)) := by
  have hPQ : P.pinch X - Q.pinch X = P.pinch (X - Q.pinch X) := by
    have hsub : P.pinch (X - Q.pinch X) = P.pinch X - P.pinch (Q.pinch X) := by
      unfold PeircePartition.pinch
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, P.pinch_comp_of_refines_right hR X]
  have hPQ_star : P.pinch (star X) - Q.pinch (star X) = P.pinch (star X - Q.pinch (star X)) := by
    have hsub : P.pinch (star X - Q.pinch (star X)) =
        P.pinch (star X) - P.pinch (Q.pinch (star X)) := by
      unfold PeircePartition.pinch
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, P.pinch_comp_of_refines_right hR (star X)]
  have hsplit : X - Q.pinch X = (X - P.pinch X) + (P.pinch X - Q.pinch X) := by abel
  have hexp :
      star (X - Q.pinch X) * (X - Q.pinch X) =
        star (X - P.pinch X) * (X - P.pinch X) +
          star (X - P.pinch X) * (P.pinch X - Q.pinch X) +
          star (P.pinch X - Q.pinch X) * (X - P.pinch X) +
          star (P.pinch X - Q.pinch X) * (P.pinch X - Q.pinch X) := by
    calc
      star (X - Q.pinch X) * (X - Q.pinch X)
          = star ((X - P.pinch X) + (P.pinch X - Q.pinch X)) *
              ((X - P.pinch X) + (P.pinch X - Q.pinch X)) := by rw [← hsplit]
      _ = (star (X - P.pinch X) + star (P.pinch X - Q.pinch X)) *
            ((X - P.pinch X) + (P.pinch X - Q.pinch X)) := by rw [star_add]
      _ = star (X - P.pinch X) * (X - P.pinch X) +
            star (X - P.pinch X) * (P.pinch X - Q.pinch X) +
            star (P.pinch X - Q.pinch X) * (X - P.pinch X) +
            star (P.pinch X - Q.pinch X) * (P.pinch X - Q.pinch X) := by noncomm_ring
  have hc1 : τ (star (X - P.pinch X) * (P.pinch X - Q.pinch X)) = 0 := by
    rw [hPQ, star_sub, pinch_star P hPsa X]
    exact trace_pinch_orthog_left P τ hcyc (X - Q.pinch X) (star X)
  have hc2 : τ (star (P.pinch X - Q.pinch X) * (X - P.pinch X)) = 0 := by
    rw [star_sub, pinch_star P hPsa X, pinch_star Q hQsa X, hPQ_star]
    exact trace_pinch_orthog_right P τ hcyc (star X - Q.pinch (star X)) X
  rw [hexp, map_add, map_add, map_add, hc1, hc2]
  abel

end TowerEntropyAndTTN

end InfoGeometry.OperatorAlgebra.PeirceRefinementTowerAndFiveGrading
