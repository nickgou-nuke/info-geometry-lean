/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace ArithmeticSpectralDeterminant

open Matrix
open scoped BigOperators

/-- Resolvent operator `R(z, H) = (z • 1 - H)⁻¹`. -/
def resolvent {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H)⁻¹

/-- Characteristic determinant `P_H(z) = det(z • 1 - H)`. -/
def charDet {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) : ℂ :=
  Matrix.det (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H)

/-- First resolvent identity: `(zI - H)⁻¹ - (wI - H)⁻¹ = (w - z) (zI - H)⁻¹ (wI - H)⁻¹`. -/
theorem resolvent_sub_resolvent {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {z w : ℂ}
    (hz : IsUnit (Matrix.det (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H)))
    (hw : IsUnit (Matrix.det (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H))) :
    resolvent H z - resolvent H w = (w - z) • (resolvent H z * resolvent H w) := by
  unfold resolvent
  set A := z • (1 : Matrix (Fin n) (Fin n) ℂ) - H
  set B := w • (1 : Matrix (Fin n) (Fin n) ℂ) - H
  have hAB : B - A = (w - z) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j
    simp [A, B, sub_smul]
    ring
  calc A⁻¹ - B⁻¹
      = A⁻¹ * (1 : Matrix (Fin n) (Fin n) ℂ) - (1 : Matrix (Fin n) (Fin n) ℂ) * B⁻¹ := by
          simp
    _ = A⁻¹ * (B * B⁻¹) - (A⁻¹ * A) * B⁻¹ := by
          rw [Matrix.mul_nonsing_inv B hw, Matrix.nonsing_inv_mul A hz]
    _ = A⁻¹ * (B - A) * B⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = A⁻¹ * ((w - z) • (1 : Matrix (Fin n) (Fin n) ℂ)) * B⁻¹ := by
          rw [hAB]
    _ = (w - z) • (A⁻¹ * B⁻¹) := by
          simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Entrywise derivative of `z ↦ z • 1 - H` is `1`. -/
private theorem hasDerivAt_charMat_entry {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (w • (1 : Matrix (Fin n) (Fin n) ℂ) - H) i j)
      ((1 : Matrix (Fin n) (Fin n) ℂ) i j) z := by
  by_cases hij : i = j
  · subst hij
    simpa using (hasDerivAt_id z).sub_const (H i i)
  · simp [hij, hasDerivAt_const]

/-- Product over a `Finset` is differentiable with logarithmic derivative equal to the sum of derivatives. -/
private theorem hasDerivAt_finset_prod_c {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℂ → ℂ) (f' : α → ℂ → ℂ) (z : ℂ)
    (hf : ∀ a ∈ s, HasDerivAt (f a) (f' a z) z) :
    HasDerivAt (fun w => ∏ a ∈ s, f a w)
      (∑ a ∈ s, f' a z * ∏ b ∈ s.erase a, f b z) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | @insert a s ha ih =>
      have hfa : HasDerivAt (f a) (f' a z) z := hf a (Finset.mem_insert_self a s)
      have hfs : HasDerivAt (fun w => ∏ b ∈ s, f b w)
          (∑ b ∈ s, f' b z * ∏ c ∈ s.erase b, f c z) z :=
        ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      have hmul := hfa.mul hfs
      simp only [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      convert hmul using 1
      rw [Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun b hb => ?_
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have her : (insert a s).erase b = insert a (s.erase b) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hx, h⟩ => h.elim (fun hxa => Or.inl hxa) (fun hxs => Or.inr ⟨hx, hxs⟩),
          fun h => h.elim (fun hxa => ⟨hxa ▸ hba.symm, Or.inl hxa⟩)
            (fun ⟨hx, hxs⟩ => ⟨hx, Or.inr hxs⟩)⟩
      rw [her, Finset.prod_insert (by simp [ha])]
      ring

/-- Jacobi's formula for `charDet H z = det(zI - H)`:
    `d/dz det(zI - H) = Tr(adjugate(zI - H))`. -/
theorem hasDerivAt_charDet_adjugate {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    HasDerivAt (charDet H) (Matrix.trace (Matrix.adjugate (z • 1 - H))) z := by
  classical
  let M : ℂ → Matrix (Fin n) (Fin n) ℂ := fun w => w • 1 - H
  have hdet : charDet H = fun w =>
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M w (σ i) i := by
    ext w
    rw [charDet, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  have hsum : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun w => (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin n, M w (σ i) i)
        ((Equiv.Perm.sign σ : ℂ) * ∑ i : Fin n,
          (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i *
            ∏ j ∈ Finset.univ.erase i, M z (σ j) j) z := by
    intro σ
    exact (hasDerivAt_finset_prod_c Finset.univ (fun i w => M w (σ i) i)
      (fun i _ => (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i) z
      (fun i _ => hasDerivAt_charMat_entry H (σ i) i z)).const_mul _
  convert HasDerivAt.fun_sum (fun σ _ => hsum σ) using 1
  -- Match the double sum to `trace (adjugate (M z))`
  unfold Matrix.trace
  simp only [Matrix.diag, Matrix.adjugate_apply]
  -- Expand `det (updateRow (M z) i (Pi.single i 1))`
  have htr : ∀ i : Fin n,
      Matrix.det (Matrix.updateRow (M z) i (Pi.single i 1)) =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i *
            ∏ j ∈ Finset.univ.erase i, M z (σ j) j) := by
    intro i
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    by_cases hσ : σ i = i
    · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      · simp [Matrix.updateRow, Function.update, hσ, Matrix.one_apply]
      · refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        have hσj : σ j ≠ i := fun h => hji (σ.injective (h.trans hσ.symm))
        simp [Matrix.updateRow, Function.update, hσj]
    · have h0 : (1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i = 0 := Matrix.one_apply_ne hσ
      rw [h0, zero_mul]
      refine Finset.prod_eq_zero (Finset.mem_univ (σ⁻¹ i)) ?_
      have hne : Equiv.symm σ i ≠ i := fun h =>
        hσ ((congrArg σ h).symm.trans (Equiv.apply_symm_apply σ i))
      simp [Matrix.updateRow, Function.update, Pi.single_apply, hne, Equiv.apply_symm_apply]
  have htr_sum :
      (∑ i : Fin n, Matrix.det (Matrix.updateRow (M z) i (Pi.single i 1))) =
        ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℂ) *
          ((1 : Matrix (Fin n) (Fin n) ℂ) (σ i) i *
            ∏ j ∈ Finset.univ.erase i, M z (σ j) j) :=
    Finset.sum_congr rfl fun i _ => htr i
  rw [htr_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.mul_sum]

/-- **Certified trace-determinant-resolvent identity**:
    When `zI - H` is invertible, `d/dz det(zI - H) = det(zI - H) * Tr((zI - H)⁻¹)`. -/
theorem hasDerivAt_charDet {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : IsUnit (charDet H z)) :
    HasDerivAt (charDet H) (charDet H z * Matrix.trace (resolvent H z)) z := by
  have h0 := hasDerivAt_charDet_adjugate H z
  have hadj : Matrix.adjugate (z • (1 : Matrix (Fin n) (Fin n) ℂ) - H) =
      charDet H z • resolvent H z := by
    unfold resolvent charDet
    set M := z • (1 : Matrix (Fin n) (Fin n) ℂ) - H
    have hunit : IsUnit M.det := hz
    have hd0 : M.det ≠ 0 := hunit.ne_zero
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hd0,
      one_smul]
  rw [hadj, Matrix.trace_smul, smul_eq_mul] at h0
  exact h0

/-- **Complex logarithmic derivative of characteristic determinant**:
    `(d/dz log det(zI - H)) = Tr((zI - H)⁻¹)` on the slit plane. -/
theorem hasDerivAt_log_charDet {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) {z : ℂ}
    (hz : charDet H z ∈ Complex.slitPlane) :
    HasDerivAt (fun w => Complex.log (charDet H w)) (Matrix.trace (resolvent H z)) z := by
  have hne : charDet H z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hunit : IsUnit (charDet H z) := isUnit_iff_ne_zero.mpr hne
  have hd := (hasDerivAt_charDet H hunit).clog hz
  convert hd using 1
  field_simp [hne]

end ArithmeticSpectralDeterminant
