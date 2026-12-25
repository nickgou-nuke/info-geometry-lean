/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.CellRefinement
import InfoGeometry.Nuclear.PairEnergyBounds
import InfoGeometry.Nuclear.GolayPairWeights
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Twelve-Orbital Pairing Hierarchy and Adaptive Equitable Synthesis

Unifies nuclear pair-space combinatorics, a uniform all-to-all pair-hopping
matrix, equitable partition refinement, and variational Rayleigh energy
bracketing. The constant matrix model below is not a Richardson–Gaudin Bethe
Hamiltonian or an exact solution of the nuclear pairing spectrum:

1. `twelveOrbital_card_identities`:
   exact cardinalities for the 12-orbital pairing hierarchy (`C(12, 2) = 66`,
   `C(12, 4) = 495`, `C(12, 5) = 792`, `C(12, 6) = 924`, `2^12 = 4096`) paired
   with the extended Golay codeword/octad counts (`4096`, `759`).
2. `allToAllPairing` & `collective_pair_eigenvec`:
   the uniform pairing operator `G_ij = -g` on `C` orbits satisfies
   `G *ᵥ 1 = (-(g * card C)) • 1` (`collective` ground mode) while every
   zero-sum mode `∑ v = 0` is annihilated (`seniority_zero_mode`).
3. `adaptive_pairing_synthesis`:
   packages discrete exactness (`cellProj id = 1`), Rayleigh bracketing of every
   equitable quotient mode, and the forced cell-split discrepancy whenever
   equitability fails.
-/

namespace InfoGeometry.Nuclear.AdaptivePairing

open scoped BigOperators Matrix
open InfoGeometry.Combinatorics.ExtendedBinaryGolay
open InfoGeometry.Nuclear.EquitableReduction
open InfoGeometry.Nuclear.CellLeakage
open InfoGeometry.Nuclear.CellRefinement
open InfoGeometry.Nuclear.PairEnergyBounds
open InfoGeometry.Nuclear.GolayPairWeights

section TwelveOrbitalCombinatorics

/-- Exact binomial hierarchy for `N = 12` doubly degenerate levels and Golay codeweights. -/
theorem twelveOrbital_card_identities :
    Nat.choose 12 2 = 66 ∧
      Nat.choose 12 4 = 495 ∧
      Nat.choose 12 5 = 792 ∧
      Nat.choose 12 6 = 924 ∧
      2 ^ 12 = 4096 ∧
      code.card = 4096 ∧
      encodedWeightEightWords.card = 759 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide,
    pairSpace_card_identities.2.2.1, pairSpace_card_identities.2.2.2⟩

end TwelveOrbitalCombinatorics

section ConstantPairingModel

variable {C : Type*} [Fintype C]

/-- Constant all-to-all pair-hopping matrix `-g • J_all` over `C` levels. -/
def allToAllPairing (g : ℝ) : Matrix C C ℝ :=
  fun _ _ => -g

omit [Fintype C] in
theorem allToAllPairing_transpose (g : ℝ) :
    (allToAllPairing (C := C) g)ᵀ = allToAllPairing (C := C) g := by
  ext i j
  rfl

/-- Symmetric uniform collective pairing mode `(1 : C → ℝ)` has eigenvalue `-g * |C|`. -/
theorem collective_pair_eigenvec (g : ℝ) :
    allToAllPairing (C := C) g *ᵥ (fun _ => (1 : ℝ)) =
      (-(g * (Fintype.card C : ℝ))) • (fun _ => (1 : ℝ)) := by
  ext c
  simp [allToAllPairing, Matrix.mulVec, dotProduct, mul_comm]

/-- Any zero-sum seniority mode (`∑ c, v c = 0`) is annihilated by uniform pair hopping. -/
theorem seniority_zero_mode (g : ℝ) {v : C → ℝ} (hv : ∑ c : C, v c = 0) :
    allToAllPairing (C := C) g *ᵥ v = 0 := by
  ext c
  simp only [allToAllPairing, Matrix.mulVec, dotProduct, Pi.zero_apply]
  calc
    (∑ j : C, (-g) * v j) = (-g) * ∑ j : C, v j := by rw [← Finset.mul_sum]
    _ = 0 := by rw [hv, mul_zero]

end ConstantPairingModel

section SynthesisPackage

variable {I C : Type*} [Fintype I] [Fintype C] [DecidableEq I] [DecidableEq C]

/-- **Adaptive Equitable Pairing Synthesis:**
For any symmetric pairing Hamiltonian `H` (`Hᵀ = H`) and cell partition `part : I → C`:
1. The finest discrete partition `id` has zero leakage and `cellProj id = 1`;
2. Every non-negative leakage energy vanishes iff `IsEquitable H part (quotientMatrix part H)`
   (under cell nonemptiness);
3. If `¬ IsEquitable H part (quotientMatrix part H)`, some cell contains a pair `(i₁, i₂)`
   with unequal target cell sums forcing refinement;
4. Any lifted equitable quotient eigenvector lies within the exact spectral interval `[μ₀, μ₁]`
   of `H`. -/
theorem adaptive_pairing_synthesis (H : Matrix I I ℝ) (hH : H.IsHermitian)
    (part : I → C) (hnonempty : ∀ c : C, ∃ i : I, part i = c)
    {μ₀ μ₁ : ℝ} (hlo : ∀ k : I, μ₀ ≤ hH.eigenvalues k)
    (hhi : ∀ k : I, hH.eigenvalues k ≤ μ₁) :
    quotientMatrix (id : I → I) H = H ∧
      (0 ≤ Matrix.trace (cellProj part * H * (1 - cellProj part) * H * cellProj part)) ∧
      (IsEquitable H part (quotientMatrix part H) ↔
        (1 - cellProj part) * H * cellProj part = 0) ∧
      ((¬ IsEquitable H part (quotientMatrix part H)) →
        ∃ (i₁ i₂ : I) (c' : C), part i₁ = part i₂ ∧
          (∑ j : I, if part j = c' then H i₁ j else 0) ≠
            (∑ j : I, if part j = c' then H i₂ j else 0)) ∧
      (∀ (B : Matrix C C ℝ), H * cellInd part = cellInd part * B →
        ∀ (v : C → ℝ) (μ : ℝ), B *ᵥ v = μ • v → cellInd part *ᵥ v ≠ 0 →
          μ₀ ≤ μ ∧ μ ≤ μ₁) := by
  have hHT : Hᵀ = H := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH.eq
  refine ⟨(discrete_partition_exact H).1,
    leakage_energy_nonneg part hnonempty H hHT,
    (equitable_four_way_iff part hnonempty H hHT).1,
    fun hne => exists_split_pair_of_not_equitable H part hne,
    fun B hInt v μ heig hne =>
      equitable_eigenvalue_between hH hInt heig hne hlo hhi⟩

end SynthesisPackage

end InfoGeometry.Nuclear.AdaptivePairing
