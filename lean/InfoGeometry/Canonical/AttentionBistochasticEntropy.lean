/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Convex.Jensen
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.LinearAlgebra.Matrix.ToLin
set_option autoImplicit false

/-!
# Shannon entropy under finite doubly stochastic mixing

For a probability vector `p` and a finite doubly stochastic matrix `M`, the
entropy of `M *ᵥ p` is at least the entropy of `p`. The proof uses Jensen's
inequality for Mathlib's convex KL integrand on `[0, ∞)`, then sums with the
column-balance equations. Zero coordinates are allowed; `Real.log 0 = 0`
implements the standard `0 log 0 = 0` convention in the displayed finite sum.
-/

open scoped BigOperators

namespace InfoGeometry.Canonical.Attention

/-- Finite Shannon entropy expression, with the usual zero-coordinate
convention inherited from `Real.log 0 = 0`. -/
noncomputable def finiteShannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- A finite doubly stochastic matrix cannot decrease Shannon entropy.

The row sums make each output coordinate a convex combination of input
coordinates. Jensen's inequality for `InformationTheory.klFun` gives a
coordinatewise bound; column balance makes the total KL-integrand sum
contractive. Since both vectors have total mass one, the affine terms in
`klFun x = x log x + 1 - x` cancel, yielding the entropy inequality. -/
theorem bistochastic_mulVec_probability_entropy
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (p : Fin n → ℝ)
    (hM_nonneg : ∀ i j, 0 ≤ M i j)
    (hM_rows : ∀ i, ∑ j, M i j = 1)
    (hM_cols : ∀ j, ∑ i, M i j = 1)
    (hp_nonneg : ∀ i, 0 ≤ p i)
    (hp_sum : ∑ i, p i = 1) :
    (∀ i, 0 ≤ (M.mulVec p) i) ∧
      (∑ i, (M.mulVec p) i = 1) ∧
      finiteShannonEntropy p ≤ finiteShannonEntropy (M.mulVec p) := by
  let q : Fin n → ℝ := M.mulVec p
  have hq_apply (i : Fin n) : q i = ∑ j, M i j * p j := by
    simp [q, Matrix.mulVec, dotProduct]
  have hq_nonneg : ∀ i, 0 ≤ q i := by
    intro i
    rw [hq_apply]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hM_nonneg i j) (hp_nonneg j)
  have hq_sum : ∑ i, q i = 1 := by
    calc
      ∑ i, q i = ∑ i, ∑ j, M i j * p j := by
        simp_rw [hq_apply]
      _ = ∑ j, ∑ i, M i j * p j := Finset.sum_comm
      _ = ∑ j, (∑ i, M i j) * p j := by
        simp_rw [← Finset.sum_mul]
      _ = ∑ j, p j := by simp_rw [hM_cols, one_mul]
      _ = 1 := hp_sum
  have hkl (i : Fin n) :
      InformationTheory.klFun (q i) ≤
        ∑ j, M i j * InformationTheory.klFun (p j) := by
    rw [hq_apply]
    have hjensen := InformationTheory.convexOn_klFun.map_sum_le
      (t := Finset.univ) (w := fun j => M i j) (p := p)
      (fun j _ => hM_nonneg i j)
      (hM_rows i)
      (fun j _ => Set.mem_Ici.mpr (hp_nonneg j))
    simpa only [smul_eq_mul] using hjensen
  have hkl_sum :
      (∑ i, InformationTheory.klFun (q i)) ≤
        ∑ i, InformationTheory.klFun (p i) := by
    calc
      ∑ i, InformationTheory.klFun (q i) ≤
          ∑ i, ∑ j, M i j * InformationTheory.klFun (p j) :=
        Finset.sum_le_sum (fun i _ => hkl i)
      _ = ∑ j, ∑ i, M i j * InformationTheory.klFun (p j) :=
        Finset.sum_comm
      _ = ∑ j, (∑ i, M i j) * InformationTheory.klFun (p j) := by
        simp_rw [← Finset.sum_mul]
      _ = ∑ j, InformationTheory.klFun (p j) := by
        simp_rw [hM_cols, one_mul]
  have kl_sum_formula (r : Fin n → ℝ) (hr : ∑ i, r i = 1) :
      (∑ i, InformationTheory.klFun (r i)) =
        (∑ i, r i * Real.log (r i)) + (n : ℝ) - 1 := by
    calc
      ∑ i, InformationTheory.klFun (r i) =
          ∑ i, (r i * Real.log (r i) + 1 - r i) := by
        simp [InformationTheory.klFun]
      _ = (∑ i, r i * Real.log (r i)) + (∑ i, (1 : ℝ)) - ∑ i, r i := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i, r i * Real.log (r i)) + (n : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, hr]
  have hlog_sum :
      (∑ i, q i * Real.log (q i)) ≤ ∑ i, p i * Real.log (p i) := by
    rw [kl_sum_formula q hq_sum, kl_sum_formula p hp_sum] at hkl_sum
    exact (add_le_add_iff_right ((n : ℝ) - 1)).1 (by simpa [add_sub_assoc] using hkl_sum)
  refine ⟨hq_nonneg, hq_sum, ?_⟩
  unfold finiteShannonEntropy
  exact neg_le_neg hlog_sum

end InfoGeometry.Canonical.Attention
