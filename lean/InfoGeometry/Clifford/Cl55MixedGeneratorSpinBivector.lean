/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.Cl55CARSpinAutomorphism
import InfoGeometry.Clifford.Cl55SpinBivectorImage
import InfoGeometry.Canonical.Cl55InfinitySourceSinkGrading
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic
import Mathlib.Algebra.Module.Basic
set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace InfoGeometry.Clifford.Clifford55

open InfoGeometry.Clifford.Cl55SpinBivectorImage
open InfoGeometry.Canonical.Cl55InfinitySourceSinkGrading

theorem polar_Q55_nbar_pair_n_pair (i j : Fin 5) :
    QuadraticMap.polar Q55 (nbar_pair i) (n_pair j) = if i = j then 4 else 0 := by
  classical
  fin_cases i <;> fin_cases j <;>
    simp [QuadraticMap.polar, Q55_apply, nbar_pair, n_pair, e_pos, f_neg,
      Fin.sum_univ_succ, pow_two] <;>
    norm_num

theorem mixedGenerator55_mem_spinBivector55 (i j : Fin 5) :
    mixedGenerator55 i j ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  have hkey : mixedGenerator55 i j =
      (1 / 8 : ℝ) • (ι55 (nbar_pair i) * ι55 (n_pair j) - ι55 (n_pair j) * ι55 (nbar_pair i)) := by
    unfold mixedGenerator55 creation55 annihilation55
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hB_gen : ι55 (n_pair j) * ι55 (nbar_pair i) =
        (if i = j then (4 : ℝ) else 0) • (1 : Cl55) - ι55 (nbar_pair i) * ι55 (n_pair j) := by
      have hAB_gen : ι55 (nbar_pair i) * ι55 (n_pair j) +
          ι55 (n_pair j) * ι55 (nbar_pair i) =
          (if i = j then (4 : ℝ) else 0) • (1 : Cl55) := by
        rw [CliffordAlgebra.ι_mul_ι_add_swap, polar_Q55_nbar_pair_n_pair,
          Algebra.algebraMap_eq_smul_one]
      rw [← hAB_gen]; abel
    rw [hB_gen]
    by_cases hij : i = j
    · rw [ite_eq_left hij, ite_eq_left hij]
      module
    · rw [ite_eq_right hij, ite_eq_right hij]
      simp only [zero_smul, zero_sub, sub_zero]
      module

  rw [hkey]
  exact (SpinBivector55 : LieSubalgebra ℝ Cl55).smul_mem (1 / 8 : ℝ)
    (LieSubalgebra.subset_lieSpan (Set.mem_range_self (nbar_pair i, n_pair j)))

/-- The n+ source sector word `sourcePair55 i = creation55 4 * creation55 i`
is a native spin bivector for `i ≠ 4`, and trivially zero (hence a bivector)
for `i = 4`. -/
theorem sourcePair55_mem_spinBivector55 (i : Fin 5) :
    sourcePair55 i ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  by_cases hi : i = 4
  · subst hi
    simpa [sourcePair55_same_mode_zero] using Submodule.zero_mem _
  · have h₁ : sourcePair55 i = creation55 4 * creation55 i := by
      simp [sourcePair55, infinityClifford55_eq_creation55]
    rw [h₁]
    -- creation55 4 * creation55 i = (1/4) • ι(nbar_4) * ι(nbar_i)
    -- Since nbar_4 and nbar_i anticommute for i ≠ 4:
    -- ι(nbar_i) * ι(nbar_4) = -(ι(nbar_4) * ι(nbar_i))
    -- So creation55 4 * creation55 i = (1/8) • (ι(nbar_4) * ι(nbar_i) - ι(nbar_i) * ι(nbar_4))
    have h₂ : creation55 4 * creation55 i = (1 / 4 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
      calc
        creation55 4 * creation55 i =
          ((1 / 2 : ℝ) • ι55 (nbar_pair 4)) * ((1 / 2 : ℝ) • ι55 (nbar_pair i)) := by
            simp [creation55, smul_mul_assoc, mul_smul_comm, smul_smul]
            <;> ring_nf
        _ = (1 / 4 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
          simp [smul_smul]
          <;> ring_nf
    have hAB : QuadraticMap.polar Q55 (nbar_pair 4) (nbar_pair i) = 0 := by
      classical
      fin_cases i <;> norm_num [hi] <;>
      (try simp_all [hi]) <;>
      (try norm_num) <;>
      (try
        simp [QuadraticMap.polar, Q55_apply, nbar_pair, e_pos, f_neg,
          Fin.sum_univ_succ, pow_two] at * <;>
        norm_num <;>
        linarith)
    have hAnti : ι55 (nbar_pair i) * ι55 (nbar_pair 4) =
        -(ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
      have h₁ : ι55 (nbar_pair 4) * ι55 (nbar_pair i) +
          ι55 (nbar_pair i) * ι55 (nbar_pair 4) = 0 := by
        rw [CliffordAlgebra.ι_mul_ι_add_swap, hAB]
        <;> simp [Algebra.algebraMap_eq_smul_one]
      have h₂ : ι55 (nbar_pair i) * ι55 (nbar_pair 4) = -(ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
        rw [eq_neg_of_add_eq_zero_right h₁]
        <;> simp [add_comm]
      exact h₂
    have hSum : ι55 (nbar_pair 4) * ι55 (nbar_pair i) - ι55 (nbar_pair i) * ι55 (nbar_pair 4) =
        2 • (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
      calc
        ι55 (nbar_pair 4) * ι55 (nbar_pair i) - ι55 (nbar_pair i) * ι55 (nbar_pair 4)
          = ι55 (nbar_pair 4) * ι55 (nbar_pair i) - (-(ι55 (nbar_pair 4) * ι55 (nbar_pair i))) := by
            rw [hAnti]
          _ = ι55 (nbar_pair 4) * ι55 (nbar_pair i) + ι55 (nbar_pair 4) * ι55 (nbar_pair i) := by
            abel
          _ = 2 • (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := by
            simp [two_smul]
            <;> abel
    have h₃ : (1 / 4 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) =
        (1 / 8 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i) - ι55 (nbar_pair i) * ι55 (nbar_pair 4)) := by
      rw [hAnti]
      module
    have hkey : creation55 4 * creation55 i =
        (1 / 8 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i) -
          ι55 (nbar_pair i) * ι55 (nbar_pair 4)) := by
      calc
        creation55 4 * creation55 i = (1 / 4 : ℝ) •
            (ι55 (nbar_pair 4) * ι55 (nbar_pair i)) := h₂
        _ = (1 / 8 : ℝ) • (ι55 (nbar_pair 4) * ι55 (nbar_pair i) -
            ι55 (nbar_pair i) * ι55 (nbar_pair 4)) := by rw [h₃]
    rw [hkey]
    exact (SpinBivector55 : LieSubalgebra ℝ Cl55).smul_mem (1 / 8 : ℝ)
      (LieSubalgebra.subset_lieSpan
        (Set.mem_range_self (nbar_pair 4, nbar_pair i)))

/-- The n- sink sector word `sinkPair55 j = annihilation55 4 * annihilation55 j`
is a native spin bivector for `j ≠ 4`, and trivially zero (hence a bivector)
for `j = 4`. -/
theorem sinkPair55_mem_spinBivector55 (j : Fin 5) :
    sinkPair55 j ∈ (SpinBivector55 : LieSubalgebra ℝ Cl55) := by
  by_cases hj : j = 4
  · subst hj
    simpa [sinkPair55_same_mode_zero] using Submodule.zero_mem _
  · have h₁ : sinkPair55 j = annihilation55 4 * annihilation55 j := by
      simp [sinkPair55, originClifford55_eq_annihilation55]
    rw [h₁]
    have h₂ : annihilation55 4 * annihilation55 j = (1 / 4 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j)) := by
      calc
        annihilation55 4 * annihilation55 j =
          ((1 / 2 : ℝ) • ι55 (n_pair 4)) * ((1 / 2 : ℝ) • ι55 (n_pair j)) := by
            simp [annihilation55, smul_mul_assoc, mul_smul_comm, smul_smul]
            <;> ring_nf
        _ = (1 / 4 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j)) := by
          simp [smul_smul]
          <;> ring_nf
    have hAB : QuadraticMap.polar Q55 (n_pair 4) (n_pair j) = 0 := by
      classical
      fin_cases j <;> norm_num [hj] <;>
      (try simp_all [hj]) <;>
      (try norm_num) <;>
      (try
        simp [QuadraticMap.polar, Q55_apply, n_pair, e_pos, f_neg,
          Fin.sum_univ_succ, pow_two] at * <;>
        norm_num <;>
        linarith)
    have hAnti : ι55 (n_pair j) * ι55 (n_pair 4) =
        -(ι55 (n_pair 4) * ι55 (n_pair j)) := by
      have h₁ : ι55 (n_pair 4) * ι55 (n_pair j) +
          ι55 (n_pair j) * ι55 (n_pair 4) = 0 := by
        rw [CliffordAlgebra.ι_mul_ι_add_swap, hAB]
        <;> simp [Algebra.algebraMap_eq_smul_one]
      have h₂ : ι55 (n_pair j) * ι55 (n_pair 4) = -(ι55 (n_pair 4) * ι55 (n_pair j)) := by
        rw [eq_neg_of_add_eq_zero_right h₁]
        <;> simp [add_comm]
      exact h₂
    have hSum : ι55 (n_pair 4) * ι55 (n_pair j) - ι55 (n_pair j) * ι55 (n_pair 4) =
        2 • (ι55 (n_pair 4) * ι55 (n_pair j)) := by
      calc
        ι55 (n_pair 4) * ι55 (n_pair j) - ι55 (n_pair j) * ι55 (n_pair 4)
          = ι55 (n_pair 4) * ι55 (n_pair j) - (-(ι55 (n_pair 4) * ι55 (n_pair j))) := by
            rw [hAnti]
          _ = ι55 (n_pair 4) * ι55 (n_pair j) + ι55 (n_pair 4) * ι55 (n_pair j) := by
            abel
          _ = 2 • (ι55 (n_pair 4) * ι55 (n_pair j)) := by
            simp [two_smul]
            <;> abel
    have h₃ : (1 / 4 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j)) =
        (1 / 8 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j) - ι55 (n_pair j) * ι55 (n_pair 4)) := by
      rw [hAnti]
      module
    have hkey : annihilation55 4 * annihilation55 j =
        (1 / 8 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j) -
          ι55 (n_pair j) * ι55 (n_pair 4)) := by
      calc
        annihilation55 4 * annihilation55 j = (1 / 4 : ℝ) •
            (ι55 (n_pair 4) * ι55 (n_pair j)) := h₂
        _ = (1 / 8 : ℝ) • (ι55 (n_pair 4) * ι55 (n_pair j) -
            ι55 (n_pair j) * ι55 (n_pair 4)) := by rw [h₃]
    rw [hkey]
    exact (SpinBivector55 : LieSubalgebra ℝ Cl55).smul_mem (1 / 8 : ℝ)
      (LieSubalgebra.subset_lieSpan
        (Set.mem_range_self (n_pair 4, n_pair j)))

end InfoGeometry.Clifford.Clifford55
