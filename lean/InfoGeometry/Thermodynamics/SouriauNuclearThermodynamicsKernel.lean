/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Souriau Lie-Group Nuclear Thermodynamics Kernel (Full Proofs, Native Mathlib v4.36.0)

Formalizes the exact mathematical theorems underlying `SouriauLieGroupThermodynamics.jl`:
1. **Souriau–Gibbs Normalization & Simplex Bounds:**
   For any spectral energies `k : Fin d → ℝ`, `Z = ∑ i, exp (-k i) > 0`, and
   `p i = exp (-k i) / Z` satisfies `0 < p i ≤ 1` and `∑ i, p i = 1`.
2. **Exact Souriau–Legendre Identity & Entropy Non-Negativity:**
   `Real.log Z + ∑ i, p i * k i = - ∑ i, p i * Real.log (p i) ≥ 0`.
3. **Souriau–Fisher BKM Metric Positive Semidefiniteness:**
   For any non-negative Duhamel kernel `W i j ≥ 0` and centered observables `O`,
   `g_{ac} = ∑ i j, W i j * O a i j * O c i j` is symmetric and positive semidefinite:
   `∑ a c, v a * g_{ac} * v c = ∑ i j, W i j * (∑ a, v a * O a i j)^2 ≥ 0`.
4. **Kirillov–Kostant–Souriau (KKS) 2-Form on `so(3)^*`:**
   `kksForm Q` is skew-symmetric (`(kksForm Q)ᵀ = -kksForm Q`), satisfies the exact
   kernel law `kksForm Q *ᵥ Q = 0`, and has an explicit non-commutativity witness.
-/

set_option autoImplicit false

namespace InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel

open Matrix

-- ============================================================================
-- Section 1: Souriau–Gibbs State, Legendre Identity & Entropy Non-Negativity
-- ============================================================================

section GibbsLegendre

noncomputable def souriauWeight {d : ℕ} (k : Fin d → ℝ) (i : Fin d) : ℝ :=
  Real.exp (-k i)

noncomputable def souriauZ {d : ℕ} (k : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, souriauWeight k i

noncomputable def souriauProb {d : ℕ} (k : Fin d → ℝ) (i : Fin d) : ℝ :=
  souriauWeight k i / souriauZ k

theorem souriauWeight_pos {d : ℕ} (k : Fin d → ℝ) (i : Fin d) :
    0 < souriauWeight k i :=
  Real.exp_pos (-k i)

theorem souriauZ_pos {d : ℕ} [NeZero d] (k : Fin d → ℝ) :
    0 < souriauZ k := by
  unfold souriauZ
  exact Finset.sum_pos (fun i _ => souriauWeight_pos k i) Finset.univ_nonempty

theorem souriauProb_pos {d : ℕ} [NeZero d] (k : Fin d → ℝ) (i : Fin d) :
    0 < souriauProb k i :=
  div_pos (souriauWeight_pos k i) (souriauZ_pos k)

theorem souriauProb_le_one {d : ℕ} [NeZero d] (k : Fin d → ℝ) (i : Fin d) :
    souriauProb k i ≤ 1 := by
  unfold souriauProb
  rw [div_le_one (souriauZ_pos k)]
  exact Finset.single_le_sum (fun j _ => le_of_lt (souriauWeight_pos k j)) (Finset.mem_univ i)

theorem sum_souriauProb_eq_one {d : ℕ} [NeZero d] (k : Fin d → ℝ) :
    ∑ i : Fin d, souriauProb k i = 1 := by
  unfold souriauProb
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv]
  exact div_self (ne_of_gt (souriauZ_pos k))

/-- **Exact Souriau–Legendre Identity:**
    `Φ(β) + ⟨Q, β⟩ = - ∑ i, p_i ln(p_i)`. -/
theorem souriau_legendre_entropy_identity {d : ℕ} [NeZero d] (k : Fin d → ℝ) :
    Real.log (souriauZ k) + ∑ i : Fin d, souriauProb k i * k i =
      -∑ i : Fin d, souriauProb k i * Real.log (souriauProb k i) := by
  have hZ : souriauZ k ≠ 0 := ne_of_gt (souriauZ_pos k)
  have hterm : ∀ i : Fin d,
      souriauProb k i * Real.log (souriauProb k i) =
        -(souriauProb k i * k i) - souriauProb k i * Real.log (souriauZ k) := by
    intro i
    have hw : souriauWeight k i ≠ 0 := ne_of_gt (souriauWeight_pos k i)
    have hlog : Real.log (souriauProb k i) = -k i - Real.log (souriauZ k) := by
      unfold souriauProb
      rw [Real.log_div hw hZ]
      unfold souriauWeight
      rw [Real.log_exp]
    rw [hlog]
    ring
  calc Real.log (souriauZ k) + ∑ i : Fin d, souriauProb k i * k i
      = (∑ i : Fin d, souriauProb k i) * Real.log (souriauZ k) +
          ∑ i : Fin d, souriauProb k i * k i := by
            rw [sum_souriauProb_eq_one, one_mul]
    _ = ∑ i : Fin d, (souriauProb k i * Real.log (souriauZ k) + souriauProb k i * k i) := by
          rw [Finset.sum_mul, Finset.sum_add_distrib]
    _ = -∑ i : Fin d, (-(souriauProb k i * k i) - souriauProb k i * Real.log (souriauZ k)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun i _ => by ring)
    _ = -∑ i : Fin d, souriauProb k i * Real.log (souriauProb k i) := by
          refine congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => (hterm i).symm))

/-- **Non-Negativity of Souriau–Gibbs Entropy:**
    `0 ≤ - ∑ i, p_i ln(p_i)`. -/
theorem souriau_entropy_nonneg {d : ℕ} [NeZero d] (k : Fin d → ℝ) :
    0 ≤ -∑ i : Fin d, souriauProb k i * Real.log (souriauProb k i) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg (fun i _ => ?_)
  have hp_pos : 0 < souriauProb k i := souriauProb_pos k i
  have hp_le : souriauProb k i ≤ 1 := souriauProb_le_one k i
  have hlog : Real.log (souriauProb k i) ≤ 0 := Real.log_nonpos (le_of_lt hp_pos) hp_le
  have hprod : souriauProb k i * Real.log (souriauProb k i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (le_of_lt hp_pos) hlog
  linarith

end GibbsLegendre

-- ============================================================================
-- Section 2: Souriau–Fisher BKM Metric Positive Semidefiniteness
-- ============================================================================

section BKMMetric

/-- Duhamel / BKM covariance metric `g_{ac} = ∑ i j, W_{ij} * O_a(i,j) * O_c(i,j)`. -/
def bkmMetric {m d : ℕ} (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (a c : Fin m) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, W i j * (O a i j * O c i j)

theorem bkmMetric_symm {m d : ℕ} (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (a c : Fin m) :
    bkmMetric W O a c = bkmMetric W O c a := by
  unfold bkmMetric
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

/-- **Exact Quadratic Form Identity for the Souriau–Fisher BKM Metric:**
    `∑ a c, v_a g_{ac} v_c = ∑ i j, W_{ij} (∑ a, v_a O_a(i,j))^2`. -/
theorem bkmMetric_quadForm_eq {m d : ℕ} (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (v : Fin m → ℝ) :
    ∑ a : Fin m, ∑ c : Fin m, v a * bkmMetric W O a c * v c =
      ∑ i : Fin d, ∑ j : Fin d, W i j * (∑ a : Fin m, v a * O a i j) ^ 2 := by
  unfold bkmMetric
  calc ∑ a : Fin m, ∑ c : Fin m,
        v a * (∑ i : Fin d, ∑ j : Fin d, W i j * (O a i j * O c i j)) * v c
      = ∑ a : Fin m, ∑ c : Fin m, ∑ i : Fin d, ∑ j : Fin d,
          W i j * ((v a * O a i j) * (v c * O c i j)) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun c _ => ?_))
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ a : Fin m, ∑ i : Fin d, ∑ c : Fin m, ∑ j : Fin d,
          W i j * ((v a * O a i j) * (v c * O c i j)) := by
        refine Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ i : Fin d, ∑ a : Fin m, ∑ c : Fin m, ∑ j : Fin d,
          W i j * ((v a * O a i j) * (v c * O c i j)) := Finset.sum_comm
    _ = ∑ i : Fin d, ∑ a : Fin m, ∑ j : Fin d, ∑ c : Fin m,
          W i j * ((v a * O a i j) * (v c * O c i j)) := by
        refine Finset.sum_congr rfl (fun i _ =>
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = ∑ i : Fin d, ∑ j : Fin d, ∑ a : Fin m, ∑ c : Fin m,
          W i j * ((v a * O a i j) * (v c * O c i j)) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i : Fin d, ∑ j : Fin d, W i j * (∑ a : Fin m, v a * O a i j) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [sq, Finset.sum_mul]
        simp_rw [Finset.mul_sum]

/-- **Positive Semidefiniteness of the Souriau–Fisher BKM Metric:**
    If `W i j ≥ 0` for all `i, j`, then `0 ≤ ∑ a c, v a * bkmMetric W O a c * v c`
    (yielding `C_V ≥ 0`, `I_zz ≥ 0`, `χ_p ≥ 0`, `χ_n ≥ 0`). -/
theorem bkmMetric_psd {m d : ℕ} (W : Fin d → Fin d → ℝ) (O : Fin m → Fin d → Fin d → ℝ)
    (hW : ∀ i j, 0 ≤ W i j) (v : Fin m → ℝ) :
    0 ≤ ∑ a : Fin m, ∑ c : Fin m, v a * bkmMetric W O a c * v c := by
  rw [bkmMetric_quadForm_eq]
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (hW i j) (sq_nonneg _)))

end BKMMetric

-- ============================================================================
-- Section 3: Kirillov–Kostant–Souriau (KKS) 2-Form & Kernel Law on so(3)*
-- ============================================================================

section KKSSymplecticForm

/-- Kirillov–Kostant–Souriau symplectic 2-form on `so(3)^*`:
    `kksForm Q = !![0, -Q 2, Q 1; Q 2, 0, -Q 0; -Q 1, Q 0, 0]`. -/
def kksForm (Q : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -Q 2, Q 1;
     Q 2, 0, -Q 0;
     -Q 1, Q 0, 0]

theorem kksForm_skew (Q : Fin 3 → ℝ) :
    (kksForm Q).transpose = -(kksForm Q) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kksForm]

/-- **Exact KKS Coadjoint-Orbit Kernel Law:** `kksForm Q *ᵥ Q = 0` (`kks_res = 0`). -/
theorem kksForm_mulVec_self (Q : Fin 3 → ℝ) :
    kksForm Q *ᵥ Q = 0 := by
  ext i
  fin_cases i <;> simp [kksForm, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **Non-Commutativity Witness on `so(3)^*`:** `kksForm e₁ * kksForm e₂ ≠ kksForm e₂ * kksForm e₁`. -/
theorem kksForm_noncomm_witness :
    kksForm ![1, 0, 0] * kksForm ![0, 1, 0] ≠ kksForm ![0, 1, 0] * kksForm ![1, 0, 0] := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [kksForm, Matrix.mul_apply, Fin.sum_univ_three] at h10

end KKSSymplecticForm

end InfoGeometry.Thermodynamics.SouriauNuclearThermodynamicsKernel
