/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.PeirceQuantumGeometricTensor
import InfoGeometry.Canonical.ProjectorChernWeilBianchi
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Canonical.LieJordanLeibnizDerivation

open InfoGeometry.OperatorAlgebra.PeirceQuantumGeometricTensor
open InfoGeometry.Canonical.ProjectorChernWeilBianchi
open scoped BigOperators

section LieJordan
variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Normalized Jordan product `(1/2)(XY + YX)`. -/
def jordanProd (X Y : A) : A := (1 / 2 : ℝ) • operatorJordan X Y

/-- Lie bracket `XY - YX`, reusing `operatorComm`. -/
abbrev lieBracket (X Y : A) : A := operatorComm X Y

theorem jordanProd_comm (X Y : A) : jordanProd X Y = jordanProd Y X := by
  simp only [jordanProd, operatorJordan, add_comm]

theorem lieBracket_skew (X Y : A) : lieBracket X Y = -lieBracket Y X := by
  simp only [lieBracket, operatorComm]
  noncomm_ring

theorem lieBracket_self (X : A) : lieBracket X X = 0 := by
  simp only [lieBracket, operatorComm, sub_self]

/-- Canonical Lie–Jordan split `XY = {X, Y}/2 + [X, Y]/2`. -/
theorem mul_eq_jordan_add_lie (X Y : A) :
    X * Y = jordanProd X Y + (1 / 2 : ℝ) • lieBracket X Y := by
  unfold jordanProd lieBracket operatorJordan operatorComm
  rw [← smul_add]
  have h : (X * Y + Y * X) + (X * Y - Y * X) = (2 : ℝ) • (X * Y) := by
    rw [two_smul]; abel
  rw [h, smul_smul]
  norm_num

/-- Polarization of the associative square yields the anticommutator `{X, Y}`. -/
theorem operatorJordan_eq_polarization (X Y : A) :
    operatorJordan X Y = (X + Y) * (X + Y) - X * X - Y * Y := by
  unfold operatorJordan
  noncomm_ring

/-- Jacobi identity for the associative Lie bracket. -/
theorem lieBracket_jacobi (X Y Z : A) :
    lieBracket X (lieBracket Y Z) +
      lieBracket Y (lieBracket Z X) +
      lieBracket Z (lieBracket X Y) = 0 := by
  unfold lieBracket operatorComm
  noncomm_ring

/-- Inner derivation `ad_H(X) = [H, X]` as an `ℝ`-linear map. -/
def innerDeriv (H : A) : A →ₗ[ℝ] A where
  toFun X := lieBracket H X
  map_add' X Y := by
    unfold lieBracket operatorComm
    noncomm_ring
  map_smul' r X := by
    simp only [lieBracket, operatorComm, RingHom.id_apply, smul_sub,
      Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- `innerDeriv H` satisfies the exact Leibniz identity of `ProjectorChernWeilBianchi`. -/
theorem innerDeriv_leibniz (H : A) :
    Leibniz (innerDeriv H).toAddMonoidHom := by
  intro X Y
  change H * (X * Y) - (X * Y) * H =
    (H * X - X * H) * Y + X * (H * Y - Y * H)
  noncomm_ring

/-- `innerDeriv H` is a derivation of the Lie bracket (Jacobi identity). -/
theorem innerDeriv_lie (H X Y : A) :
    innerDeriv H (lieBracket X Y) =
      lieBracket (innerDeriv H X) Y + lieBracket X (innerDeriv H Y) := by
  change lieBracket H (lieBracket X Y) =
    lieBracket (lieBracket H X) Y + lieBracket X (lieBracket H Y)
  unfold lieBracket operatorComm
  noncomm_ring

/-- `innerDeriv H` is a derivation of the normalized Jordan product. -/
theorem innerDeriv_jordan (H X Y : A) :
    innerDeriv H (jordanProd X Y) =
      jordanProd (innerDeriv H X) Y + jordanProd X (innerDeriv H Y) := by
  unfold jordanProd operatorJordan
  rw [map_smul, ← smul_add]
  congr 1
  change H * (X * Y + Y * X) - (X * Y + Y * X) * H =
    ((H * X - X * H) * Y + Y * (H * X - X * H)) +
    (X * (H * Y - Y * H) + (H * Y - Y * H) * X)
  noncomm_ring

/-- Higher iterated Leibniz rule for any `ℝ`-linear derivation `D`. -/
theorem iterated_leibniz (D : A →ₗ[ℝ] A)
    (hD : ∀ X Y, D (X * Y) = D X * Y + X * D Y) :
    ∀ (n : ℕ) (X Y : A),
      D^[n] (X * Y) =
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) • (D^[j] X * D^[n - j] Y)
  | 0, X, Y => by simp
  | n + 1, X, Y => by
    rw [Function.iterate_succ_apply', iterated_leibniz D hD n X Y, map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        D ((Nat.choose n j : ℝ) • (D^[j] X * D^[n - j] Y)) =
          (Nat.choose n j : ℝ) • (D^[j + 1] X * D^[n - j] Y) +
          (Nat.choose n j : ℝ) • (D^[j] X * D^[n - j + 1] Y) := by
      intro j _
      rw [map_smul, hD, ← Function.iterate_succ_apply' D j X,
        ← Function.iterate_succ_apply' D (n - j) Y, smul_add]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsplit1 :
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) • (D^[j + 1] X * D^[n - j] Y) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : ℝ) else (Nat.choose n (k - 1) : ℝ)) •
              (D^[k] X * D^[n + 1 - k] Y) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [if_pos rfl, zero_smul, add_zero]
      apply Finset.sum_congr rfl
      intro j _
      rw [if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel, Nat.succ_sub_succ_eq_sub]
    have hsplit2 :
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) • (D^[j] X * D^[n - j + 1] Y) =
          ∑ k ∈ Finset.range (n + 2),
            (Nat.choose n k : ℝ) • (D^[k] X * D^[n + 1 - k] Y) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), Nat.cast_zero, zero_smul, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.succ_sub hj']
    rw [hsplit1, hsplit2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [← add_smul]
    congr 1
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]

/-- Higher Leibniz rule specialized to the inner derivation `ad_H`. -/
theorem innerDeriv_iterated_leibniz (H : A) (n : ℕ) (X Y : A) :
    (innerDeriv H)^[n] (X * Y) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.choose n j : ℝ) • ((innerDeriv H)^[j] X * (innerDeriv H)^[n - j] Y) :=
  iterated_leibniz (innerDeriv H) (innerDeriv_leibniz H) n X Y

end LieJordan

section ExponentialFlow
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Inner automorphism flow generated by `H`: `Ad_{exp(tH)}(X) = exp(tH) X exp(-tH)`. -/
def adFlow (H : A) (t : ℝ) (X : A) : A :=
  NormedSpace.exp (t • H) * X * NormedSpace.exp (-(t • H))

theorem adFlow_zero (H X : A) : adFlow H 0 X = X := by
  simp [adFlow]

theorem adFlow_mul (H : A) (t : ℝ) (X Y : A) :
    adFlow H t (X * Y) = adFlow H t X * adFlow H t Y := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hinv : NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl _)),
      neg_add_cancel, NormedSpace.exp_zero]
  unfold adFlow
  calc
    NormedSpace.exp (t • H) * (X * Y) * NormedSpace.exp (-(t • H))
      = NormedSpace.exp (t • H) * X * 1 * Y * NormedSpace.exp (-(t • H)) := by
          noncomm_ring
    _ = NormedSpace.exp (t • H) * X *
          (NormedSpace.exp (-(t • H)) * NormedSpace.exp (t • H)) *
          Y * NormedSpace.exp (-(t • H)) := by
          rw [hinv]
    _ = (NormedSpace.exp (t • H) * X * NormedSpace.exp (-(t • H))) *
          (NormedSpace.exp (t • H) * Y * NormedSpace.exp (-(t • H))) := by
          noncomm_ring

theorem adFlow_add (H : A) (s t : ℝ) (X : A) :
    adFlow H (s + t) X = adFlow H s (adFlow H t X) := by
  letI : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  have hcomm : Commute (s • H) (t • H) := (Commute.refl H).smul_left s |>.smul_right t
  have hcomm_neg : Commute (-(t • H)) (-(s • H)) :=
    (hcomm.symm).neg_left.neg_right
  have hexp_pos : NormedSpace.exp ((s + t) • H) =
      NormedSpace.exp (s • H) * NormedSpace.exp (t • H) := by
    rw [add_smul, NormedSpace.exp_add_of_commute hcomm]
  have hexp_neg : NormedSpace.exp (-((s + t) • H)) =
      NormedSpace.exp (-(t • H)) * NormedSpace.exp (-(s • H)) := by
    rw [add_smul, neg_add, add_comm (-(s • H)),
      NormedSpace.exp_add_of_commute hcomm_neg]
  unfold adFlow
  rw [hexp_pos, hexp_neg]
  noncomm_ring

end ExponentialFlow

end InfoGeometry.Canonical.LieJordanLeibnizDerivation
