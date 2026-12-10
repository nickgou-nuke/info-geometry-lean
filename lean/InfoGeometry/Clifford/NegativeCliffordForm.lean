/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Negative coordinate Clifford forms

The negative coordinate quadratic form and its Clifford generators are extracted
from `CliffordExtensiveRotorsAndBiquaternions` without changing their namespace,
types, or proofs. This small owner allows signature-sensitive constructions to
reuse the existing generators without importing the historical synthesis layer.
-/

noncomputable section

namespace InfoGeometry.Clifford.CliffordExtensiveRotorsAndBiquaternions

open Matrix CliffordAlgebra
open scoped BigOperators

/-- Negative-unit quadratic form `Q(v) = - ∑ i, (v i)²` matching Clifford's `ι_r² = -1`
(`p. 352, 354`). -/
def cliffordNegSqForm (R : Type*) [CommRing R] (n : ℕ) : QuadraticForm R (Fin n → R) :=
  -∑ i : Fin n, QuadraticMap.sq.comp (LinearMap.proj i)

@[simp]
theorem cliffordNegSqForm_apply {R : Type*} [CommRing R] {n : ℕ} (v : Fin n → R) :
    cliffordNegSqForm R n v = -∑ i : Fin n, v i * v i := by
  unfold cliffordNegSqForm
  rw [_root_.neg_apply, _root_.sum_apply]
  simp [QuadraticMap.sq_apply]

theorem cliffordNegSqForm_polar {R : Type*} [CommRing R] {n : ℕ} (u v : Fin n → R) :
    QuadraticMap.polar (cliffordNegSqForm R n) u v = -((2 : R) * (u ⬝ᵥ v)) := by
  simp only [QuadraticMap.polar, cliffordNegSqForm_apply, Pi.add_apply, dotProduct]
  have hsub :
      (-∑ i : Fin n, (u i + v i) * (u i + v i)) - (-∑ i : Fin n, u i * u i) -
          (-∑ i : Fin n, v i * v i) =
        (∑ i : Fin n, u i * u i) + (∑ i : Fin n, v i * v i) -
          ∑ i : Fin n, (u i + v i) * (u i + v i) := by
    ring
  rw [hsub]
  calc
    (∑ i : Fin n, u i * u i) + (∑ i : Fin n, v i * v i) -
        ∑ i : Fin n, (u i + v i) * (u i + v i)
        = ∑ i : Fin n, (u i * u i + v i * v i - (u i + v i) * (u i + v i)) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin n, -((2 : R) * (u i * v i)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = -((2 : R) * ∑ i : Fin n, u i * v i) := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]

/-- The `r`-th elementary Clifford unit `ι_r` (`p. 351`). -/
def cGen (R : Type*) [CommRing R] (n : ℕ) (r : Fin n) :
    CliffordAlgebra (cliffordNegSqForm R n) :=
  ι (cliffordNegSqForm R n) (Pi.single r (1 : R))

@[simp]
theorem cGen_sq (R : Type*) [CommRing R] (n : ℕ) (r : Fin n) :
    cGen R n r * cGen R n r = -1 := by
  rw [cGen, ι_sq_scalar, cliffordNegSqForm_apply]
  have hsum : ∑ i : Fin n, (Pi.single r (1 : R) : Fin n → R) i *
      (Pi.single r (1 : R) : Fin n → R) i = 1 := by
    simp [Pi.single_apply]
  rw [hsum, map_neg, map_one]

theorem cGen_anticomm {R : Type*} [CommRing R] {n : ℕ} {r s : Fin n} (hrs : r ≠ s) :
    cGen R n r * cGen R n s = -(cGen R n s * cGen R n r) := by
  have hpol : QuadraticMap.polar (cliffordNegSqForm R n)
      (Pi.single r (1 : R)) (Pi.single s (1 : R)) = 0 := by
    rw [cliffordNegSqForm_polar]
    have hdot : (Pi.single r (1 : R) : Fin n → R) ⬝ᵥ (Pi.single s (1 : R) : Fin n → R) = 0 := by
      simp [dotProduct, Pi.single_apply]
      intro h
      exact False.elim (hrs h.symm)
    rw [hdot, mul_zero, neg_zero]
  have hcomm := ι_mul_ι_comm (Pi.single s (1 : R)) (Pi.single r (1 : R))
    (Q := cliffordNegSqForm R n)
  rw [QuadraticMap.polar_comm, hpol, map_zero, zero_sub] at hcomm
  change cGen R n s * cGen R n r = -(cGen R n r * cGen R n s) at hcomm
  rw [hcomm, neg_neg]

end InfoGeometry.Clifford.CliffordExtensiveRotorsAndBiquaternions
