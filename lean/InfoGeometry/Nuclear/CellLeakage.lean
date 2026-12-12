/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EquitableReduction
import InfoGeometry.Core.PeirceCompressionDefect
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Inter-Cell Leakage, Peirce Compression Defect, and Equitability Equivalence

Bridges `EquitableReduction` (`cellProj part`, `quotientMatrix part H`) to
`InfoGeometry.Core.PeirceCompressionDefect`:

1. `trace_mul_transpose_self_eq_sum_sq`:
   for any matrix `A`, `tr (A * Aᵀ) = ∑ i j, (A i j)^2 ≥ 0`, vanishing iff `A = 0`.
2. `leakageDefect_trace_eq`:
   when `P = cellProj part` and `Hᵀ = H`, the trace of the Peirce square defect
   `tr (P * H * (1 - P) * H * P)` equals the squared Frobenius norm of the
   inter-cell leakage `(1 - P) * H * P`.
3. `equitable_four_way_iff`:
   under `∀ c, ∃ i, part i = c` and `Hᵀ = H`, establishes the exact four-way equivalence:
   - `IsEquitable H part (quotientMatrix part H)`
   - `(1 - P) * H * P = 0` (zero out-of-cell leakage)
   - `P * (H * H) * P - (P * H * P) * (P * H * P) = 0` (zero Peirce compression defect)
   - `P * H = H * P` (exact cell-projector commutation).
-/

namespace InfoGeometry.Nuclear.CellLeakage

open scoped BigOperators Matrix
open InfoGeometry.Core.PeirceCompressionDefect
open InfoGeometry.Nuclear.EquitableReduction

section FrobeniusTraceAndDefect

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Trace of `A * Aᵀ` equals the sum of squared entries `∑ i j, (A i j)^2`. -/
theorem trace_mul_transpose_self (A : Matrix I J ℝ) :
    Matrix.trace (A * Aᵀ) = ∑ i : I, ∑ j : J, (A i j) ^ 2 := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply, sq]

/-- `tr (A * Aᵀ) = 0` iff `A = 0`. -/
theorem trace_mul_transpose_self_eq_zero_iff (A : Matrix I J ℝ) :
    Matrix.trace (A * Aᵀ) = 0 ↔ A = 0 := by
  rw [trace_mul_transpose_self]
  constructor
  · intro h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      Finset.sum_nonneg fun j _ => sq_nonneg (A i j)).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      sq_nonneg (A i j)).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h
    subst h
    simp

/-- Frobenius norm squared of the complementary leakage `(1 - P) * H * P` equals
`tr (P * H * (1 - P) * H * P)` when `P` and `H` are symmetric and `P * P = P`. -/
theorem trace_peirce_defect_eq_leakage_sq [DecidableEq I] (P H : Matrix I I ℝ)
    (hP : P * P = P) (hPT : Pᵀ = P) (hHT : Hᵀ = H) :
    Matrix.trace (P * H * (1 - P) * H * P) =
      Matrix.trace (((1 - P) * H * P)ᵀ * ((1 - P) * H * P)) := by
  have hQ_T : (1 - P)ᵀ = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPT]
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  have hprod :
      ((1 - P) * H * P)ᵀ * ((1 - P) * H * P) = P * H * (1 - P) * H * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPT, hHT, hQ_T]
    calc
      P * (H * (1 - P)) * ((1 - P) * H * P)
          = P * H * ((1 - P) * (1 - P)) * H * P := by simp only [Matrix.mul_assoc]
      _ = P * H * (1 - P) * H * P := by rw [hQ_idem]
  rw [hprod]

end FrobeniusTraceAndDefect

section EquitableLeakageEquivalence

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- Inter-cell leakage vanishes (`(1 - P) * H * P = 0`) iff `H * P = P * H * P`. -/
theorem leakage_zero_iff_left_absorb (P H : Matrix I I ℝ) :
    (1 - P) * H * P = 0 ↔ H * P = P * H * P := by
  have hsub : (1 - P) * H * P = H * P - P * H * P := by
    rw [sub_mul, one_mul, sub_mul]
  rw [hsub, sub_eq_zero]

/-- If `P = cellProj part` with all cells nonempty and `(1 - P) * H * P = 0`, then
`H * U = U * quotientMatrix part H`. -/
theorem equitable_of_leakage_zero (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c)
    (H : Matrix I I ℝ) (hleak : (1 - cellProj part) * H * cellProj part = 0) :
    IsEquitable H part (quotientMatrix part H) := by
  rw [← equivariant_iff_equitable]
  have hHP : H * cellProj part = cellProj part * H * cellProj part :=
    (leakage_zero_iff_left_absorb (cellProj part) H).mp hleak
  calc
    H * cellInd part
        = H * (cellProj part * cellInd part) := by rw [cellProj_mul_cellInd part hnonempty]
    _ = (H * cellProj part) * cellInd part := by rw [← Matrix.mul_assoc]
    _ = (cellProj part * H * cellProj part) * cellInd part := by rw [hHP]
    _ = cellProj part * H * (cellProj part * cellInd part) := by simp only [Matrix.mul_assoc]
    _ = cellProj part * H * cellInd part := by rw [cellProj_mul_cellInd part hnonempty]
    _ = cellInd part * quotientMatrix part H := (cellInd_mul_quotientMatrix part H).symm

/-- Conversely, if `H * U = U * quotientMatrix part H`, then `(1 - P) * H * P = 0`. -/
theorem leakage_zero_of_equitable (part : I → C)
    (H : Matrix I I ℝ) (heq : IsEquitable H part (quotientMatrix part H)) :
    (1 - cellProj part) * H * cellProj part = 0 := by
  have hInt : H * cellInd part = cellInd part * quotientMatrix part H :=
    (equivariant_iff_equitable H part (quotientMatrix part H)).mpr heq
  rw [leakage_zero_iff_left_absorb]
  calc
    H * cellProj part
        = (H * cellInd part) * invCellDiag part * (cellInd part)ᵀ := by
            unfold cellProj
            simp only [Matrix.mul_assoc]
    _ = (cellInd part * quotientMatrix part H) * invCellDiag part * (cellInd part)ᵀ := by
          rw [hInt]
    _ = (cellProj part * H * cellInd part) * invCellDiag part * (cellInd part)ᵀ := by
          rw [cellInd_mul_quotientMatrix]
    _ = cellProj part * H * (cellInd part * invCellDiag part * (cellInd part)ᵀ) := by
          simp only [Matrix.mul_assoc]
    _ = cellProj part * H * cellProj part := rfl

/-- **Four-Way Equitable Leakage Equivalence:**
For a symmetric finite Hamiltonian `H` (`Hᵀ = H`) and cell-averaging projector `P = cellProj part`
with nonempty cells, the following are equivalent:
1. `IsEquitable H part (quotientMatrix part H)`
2. `(1 - P) * H * P = 0` (zero out-of-cell leakage)
3. `P * (H * H) * P - (P * H * P) * (P * H * P) = 0` (zero Peirce square compression defect)
4. `P * H = H * P` (exact commutation with cell averaging). -/
theorem equitable_four_way_iff (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c)
    (H : Matrix I I ℝ) (hHT : Hᵀ = H) :
    let P := cellProj part
    (IsEquitable H part (quotientMatrix part H) ↔ (1 - P) * H * P = 0) ∧
      ((1 - P) * H * P = 0 ↔ P * (H * H) * P - (P * H * P) * (P * H * P) = 0) ∧
      ((1 - P) * H * P = 0 ↔ P * H = H * P) := by
  intro P
  have hP : P * P = P := cellProj_idem part hnonempty
  have hPT : Pᵀ = P := cellProj_transpose part
  refine ⟨⟨fun heq => leakage_zero_of_equitable part H heq, equitable_of_leakage_zero part hnonempty H⟩,
    ?_, ?_⟩
  · have hdef : P * (H * H) * P - (P * H * P) * (P * H * P) = P * H * (1 - P) * H * P :=
      compression_mul_defect P H H hP
    rw [hdef]
    constructor
    · intro hleak
      have hleakT : P * H * (1 - P) = 0 := by
        have h := congrArg Matrix.transpose hleak
        rw [Matrix.transpose_zero, Matrix.transpose_mul, Matrix.transpose_mul,
          hPT, hHT, Matrix.transpose_sub, Matrix.transpose_one, hPT] at h
        simpa only [Matrix.mul_assoc] using h
      calc
        P * H * (1 - P) * H * P = (P * H * (1 - P)) * (H * P) := by simp only [Matrix.mul_assoc]
        _ = 0 * (H * P) := by rw [hleakT]
        _ = 0 := zero_mul _
    · intro h0
      have htr : Matrix.trace (P * H * (1 - P) * H * P) = 0 := by rw [h0, Matrix.trace_zero]
      rw [trace_peirce_defect_eq_leakage_sq P H hP hPT hHT] at htr
      have hT : ((1 - P) * H * P)ᵀ * ((1 - P) * H * P) =
          (((1 - P) * H * P)ᵀ) * ((((1 - P) * H * P)ᵀ)ᵀ) := by
        rw [Matrix.transpose_transpose]
      rw [hT, trace_mul_transpose_self_eq_zero_iff] at htr
      have hback := congrArg Matrix.transpose htr
      rwa [Matrix.transpose_transpose, Matrix.transpose_zero] at hback
  · constructor
    · intro hleak
      have hHP : H * P = P * H * P := (leakage_zero_iff_left_absorb P H).mp hleak
      have hPH : P * H = P * H * P := by
        have h := congrArg Matrix.transpose hHP
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul, hPT, hHT] at h
        simpa only [Matrix.mul_assoc] using h
      exact hPH.trans hHP.symm
    · intro hcomm
      rw [leakage_zero_iff_left_absorb]
      calc
        H * P = P * H := hcomm.symm
        _ = P * (H * P) := by rw [← hcomm, ← Matrix.mul_assoc, hP]
        _ = P * H * P := by rw [← Matrix.mul_assoc]

/-- Exact non-negative leakage energy `tr (P * H * (1 - P) * H * P) = ∑ |((1 - P) * H * P)_{ij}|^2`. -/
theorem leakage_energy_nonneg (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c)
    (H : Matrix I I ℝ) (hHT : Hᵀ = H) :
    0 ≤ Matrix.trace (cellProj part * H * (1 - cellProj part) * H * cellProj part) := by
  have hP := cellProj_idem part hnonempty
  have hPT := cellProj_transpose part
  rw [trace_peirce_defect_eq_leakage_sq (cellProj part) H hP hPT hHT]
  have hT :
      ((1 - cellProj part) * H * cellProj part)ᵀ * ((1 - cellProj part) * H * cellProj part) =
        (((1 - cellProj part) * H * cellProj part)ᵀ) *
          ((((1 - cellProj part) * H * cellProj part)ᵀ)ᵀ) := by
    rw [Matrix.transpose_transpose]
  rw [hT, trace_mul_transpose_self]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

end EquitableLeakageEquivalence

end InfoGeometry.Nuclear.CellLeakage
