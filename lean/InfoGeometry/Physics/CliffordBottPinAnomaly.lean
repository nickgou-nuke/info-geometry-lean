/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import InfoGeometry.Physics.RealCliffordModularSpectrum

set_option autoImplicit false

noncomputable section

namespace CliffordBottPinAnomaly

open Matrix

/-- Pair of anticommuting Clifford generators `e₁² = s₁ • 1`, `e₂² = s₂ • 1`, `e₁ e₂ = -e₂ e₁`. -/
structure CliffordPair (m : ℕ) where
  e1 : Matrix (Fin m) (Fin m) ℝ
  e2 : Matrix (Fin m) (Fin m) ℝ
  s1 : ℝ
  s2 : ℝ
  sq1 : e1 * e1 = s1 • (1 : Matrix (Fin m) (Fin m) ℝ)
  sq2 : e2 * e2 = s2 • (1 : Matrix (Fin m) (Fin m) ℝ)
  anticomm : e1 * e2 = -(e2 * e1)

/-- Volume element `ω = e₁ * e₂` satisfies `ω² = -s₁ s₂ • 1`. -/
theorem cliffordPair_volume_sq {m : ℕ} (C : CliffordPair m) :
    (C.e1 * C.e2) * (C.e1 * C.e2) = (-(C.s1 * C.s2)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
  calc (C.e1 * C.e2) * (C.e1 * C.e2)
      = C.e1 * (C.e2 * C.e1) * C.e2 := by simp only [Matrix.mul_assoc]
    _ = C.e1 * (-(C.e1 * C.e2)) * C.e2 := by
        have h := congrArg Neg.neg C.anticomm
        rw [neg_neg] at h
        rw [← h]
    _ = -(C.e1 * C.e1) * (C.e2 * C.e2) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -(C.s1 • (1 : Matrix (Fin m) (Fin m) ℝ)) * (C.s2 • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
        rw [C.sq1, C.sq2]
    _ = (-(C.s1 * C.s2)) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
        rw [neg_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, neg_smul]

/-- Doubled-real `(J, ε)` realizes `CliffordPair (2*n)` with signature `(-1, +1)` and `ω² = +1`. -/
def doubledCliffordPair (n : ℕ) : CliffordPair (Fin n ⊕ Fin n |> Fintype.card) :=
  { e1 := Matrix.reindex (Fintype.equivFin (Fin n ⊕ Fin n)) (Fintype.equivFin (Fin n ⊕ Fin n))
      (RealCliffordModularSpectrum.doubledJ n)
    e2 := Matrix.reindex (Fintype.equivFin (Fin n ⊕ Fin n)) (Fintype.equivFin (Fin n ⊕ Fin n))
      (RealCliffordModularSpectrum.doubledEpsilon n)
    s1 := -1
    s2 := 1
    sq1 := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        RealCliffordModularSpectrum.doubledJ_sq, Matrix.submatrix_apply, Matrix.neg_apply,
        Matrix.one_apply, neg_smul, one_smul, Equiv.apply_eq_iff_eq]
    sq2 := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        RealCliffordModularSpectrum.doubledEpsilon_sq, Matrix.submatrix_apply, Matrix.one_apply,
        one_smul, Equiv.apply_eq_iff_eq]
    anticomm := by
      ext i j
      simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
        RealCliffordModularSpectrum.doubledJ_anticomm_doubledEpsilon, Matrix.submatrix_apply,
        Matrix.neg_apply] }

/-- Graded Pin-multiplier anomaly `((n₊ : ZMod 2) * c₊) - ((n₋ : ZMod 2) * c₋)` in `ZMod 2`. -/
def gradedPinAnomaly (nPlus nMinus : ℕ) (cPlus cMinus : ZMod 2) : ZMod 2 :=
  (nPlus : ZMod 2) * cPlus - (nMinus : ZMod 2) * cMinus

/-- **Klein–Pin Anomaly Cancellation Theorem**:
    The graded Pin multiplier vanishes whenever `n₊ ≡ n₋ (mod 2)` and `c₊ = c₋`,
    and in particular vanishes on every balanced super-Grassmannian (`n₊ = n₋`). -/
theorem gradedPinAnomaly_eq_zero_of_balanced {n : ℕ} (c : ZMod 2) :
    gradedPinAnomaly n n c c = 0 := by
  simp [gradedPinAnomaly]

theorem gradedPinAnomaly_eq_zero_of_mod_eq {nPlus nMinus : ℕ} {cPlus cMinus : ZMod 2}
    (hn : nPlus % 2 = nMinus % 2) (hc : cPlus = cMinus) :
    gradedPinAnomaly nPlus nMinus cPlus cMinus = 0 := by
  unfold gradedPinAnomaly
  have hz : (nPlus : ZMod 2) = (nMinus : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.modEq_iff_dvd.mpr (by
      exact Int.dvd_iff_emod_eq_zero.mpr (by omega))
  rw [hz, hc, sub_self]

end CliffordBottPinAnomaly
