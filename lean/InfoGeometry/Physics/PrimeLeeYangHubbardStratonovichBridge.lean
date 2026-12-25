/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.PrimeLeeYangLargeDeviation
import InfoGeometry.Physics.DRotorLeeYangAndBridges

/-!
# Finite prime-chain Hubbard--Stratonovich bridge

This file transports the existing one-dimensional Gaussian decoupling identity
to the prime-chain model's actual Ising spin carrier and prime-log weights.
The result is an exact finite-volume, zero-field partition identity; it does
not establish a thermodynamic limit or a large-deviation principle.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace InfoGeometry.Physics.PrimeLeeYangHubbardStratonovichBridge

open InfoGeometry.Canonical.PrimeLeeYangFerromagneticChain
open InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

/-- The prime-chain spin and Boolean spin carriers are equivalent. -/
private def spinConfigBoolEquiv (n : ℕ) :
    (Fin n → IsingSpin) ≃ (Fin n → Bool) where
  toFun σ i :=
    match σ i with
    | .up => false
    | .down => true
  invFun b i := if b i then .down else .up
  left_inv := by
    intro σ
    funext i
    cases h : σ i <;> simp [h]
  right_inv := by
    intro b
    funext i
    cases h : b i <;> simp [h]

private theorem weightedMagnetization_eq_bool
    {n : ℕ} (C : PrimeFerromagneticChain n) (σ : Fin n → IsingSpin) :
    PrimeFerromagneticChain.weightedMagnetization C σ =
      ∑ i : Fin n, C.siteEnergy i *
        DRotorLeeYangAndBridges.spinSign
          (spinConfigBoolEquiv n σ i) := by
  unfold PrimeFerromagneticChain.weightedMagnetization
  refine Finset.sum_congr rfl ?_
  intro i _
  cases h : σ i <;>
    simp [spinConfigBoolEquiv, h, IsingSpin.sign,
      DRotorLeeYangAndBridges.spinSign]

/-- Exact Gaussian integral representation of the finite, zero-field prime
partition function.  The variance parameter is `J = 2 β κ`, so its Gaussian
quadratic and spin interaction use the same coupling normalization. -/
theorem finitePartition_zeroField_eq_hubbardStratonovich
    {n : ℕ} (C : PrimeFerromagneticChain n) {β : ℝ}
    (hβ : 0 < β) (hκ : 0 < C.kappa) :
    finitePartition C β (fun _ => 0) =
      (Real.sqrt (2 * Real.pi * (2 * β * C.kappa)))⁻¹ *
        ∫ x : ℝ,
          Real.exp (-(x ^ 2) / (2 * (2 * β * C.kappa))) *
            ∏ i : Fin n,
              (Real.exp (x * C.siteEnergy i) +
                Real.exp (-(x * C.siteEnergy i))) := by
  let J : ℝ := 2 * β * C.kappa
  have hJ : 0 < J := by
    dsimp [J]
    positivity
  have hfinite :
      finitePartition C β (fun _ => 0) =
        ∑ σ : Fin n → IsingSpin,
          Real.exp (β * C.kappa *
            (PrimeFerromagneticChain.weightedMagnetization C σ) ^ 2) := by
    unfold finitePartition
    refine Finset.sum_congr rfl ?_
    intro σ _
    rw [boltzmannWeight_eq_rankOne_exponential]
    simp [PrimeFerromagneticChain.fieldEnergy]
  have hsum :
      (∑ σ : Fin n → IsingSpin,
        Real.exp (β * C.kappa *
          (PrimeFerromagneticChain.weightedMagnetization C σ) ^ 2)) =
      ∑ b : Fin n → Bool,
        Real.exp ((J / 2) *
          (∑ i : Fin n, C.siteEnergy i *
            DRotorLeeYangAndBridges.spinSign (b i)) ^ 2) := by
    classical
    let e := spinConfigBoolEquiv n
    refine Fintype.sum_equiv e
      (fun σ : Fin n → IsingSpin =>
        Real.exp (β * C.kappa *
          (PrimeFerromagneticChain.weightedMagnetization C σ) ^ 2))
      (fun b : Fin n → Bool =>
        Real.exp ((J / 2) *
          (∑ i : Fin n, C.siteEnergy i *
            DRotorLeeYangAndBridges.spinSign (b i)) ^ 2)) ?_
    intro σ
    have hmag : PrimeFerromagneticChain.weightedMagnetization C σ =
        ∑ i : Fin n, C.siteEnergy i *
          DRotorLeeYangAndBridges.spinSign (e σ i) := by
      simpa [e] using weightedMagnetization_eq_bool C σ
    rw [hmag]
    congr 1
    dsimp [J]
    ring
  have hHS :=
    DRotorLeeYangAndBridges.hopfield_hubbard_stratonovich
      hJ C.siteEnergy
  calc finitePartition C β (fun _ => 0)
      = ∑ σ : Fin n → IsingSpin,
          Real.exp (β * C.kappa *
            (PrimeFerromagneticChain.weightedMagnetization C σ) ^ 2) := hfinite
    _ = ∑ b : Fin n → Bool,
          Real.exp ((J / 2) *
            (∑ i : Fin n, C.siteEnergy i *
              DRotorLeeYangAndBridges.spinSign (b i)) ^ 2) := hsum
    _ = (Real.sqrt (2 * Real.pi * J))⁻¹ *
          ∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * J)) *
              ∏ i : Fin n,
                (Real.exp (x * C.siteEnergy i) +
                  Real.exp (-(x * C.siteEnergy i))) := hHS
    _ = (Real.sqrt (2 * Real.pi * (2 * β * C.kappa)))⁻¹ *
          ∫ x : ℝ,
            Real.exp (-(x ^ 2) / (2 * (2 * β * C.kappa))) *
              ∏ i : Fin n,
                (Real.exp (x * C.siteEnergy i) +
                  Real.exp (-(x * C.siteEnergy i))) := by
          simp [J]

end InfoGeometry.Physics.PrimeLeeYangHubbardStratonovichBridge
